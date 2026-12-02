-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatched_contour_symmetry_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:41.928188+00:00
-- url     : https://prove2.me/submissions/638260fb-21eb-4122-996f-28a34e5efe31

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
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_69.hex_35.Thm_OAI_DefocusingNLS_radialMatchedSpectralMode_compact_classification
import Theorems.hex_03.hex_38.Thm_OAI_DefocusingNLS_radialMatchedSpectralMode_re_lt_four
import Theorems.hex_68.hex_c8.Thm_OAI_DefocusingNLS_radialMatched_eventually_mode_line
import Theorems.hex_dc.hex_bc.Thm_OAI_DefocusingNLS_spectralMatched_caseI
import Theorems.hex_61.hex_18.Thm_OAI_DefocusingNLS_spectralMatched_caseII_normalized_boundary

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
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

theorem homogeneousPhysicalAmplitude_eq (a b s : ℝ) :
    homogeneousPhysicalAmplitude a b s =
      Complex.exp ((-(a : ℂ) + Complex.I * (b : ℂ)) * (s : ℂ)) := by
  unfold homogeneousPhysicalAmplitude
  congr 1
  push_cast
  ring_nf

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem homogeneousPhysicalDerivative_Schwartz (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (j : Fin N → Fin 12) (f : 𝓢(E, ℂ)) :
    homogeneousPhysicalDerivative a N ha ha1 hk j
      (homogeneousSchwartzEmbedding a N ha ha1 hk f) = homogeneousOrderedDerivativeL2 N j f := by
  apply LinearMap.extendOfNorm_eq (homogeneousSchwartzEmbedding_dense a N ha ha1 hk)
  refine ⟨1, fun f => ?_⟩
  simpa only [one_mul] using! homogeneousOrderedDerivativeL2_norm_le a N ha ha1 hk j f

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

theorem physicalPolarL2_ae (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 12)))) :
    physicalPolarL2 f =ᵐ[physicalPolarMeasure] fun p => f (physicalPolarPoint p) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_physicalPolarPoint

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAngularProjection
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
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

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem integrable_sphere_pairing (h G : PhysicalUnitSphere → ℂ)
    (hh : Integrable h physicalSphereMeasure) (hG : Continuous G) :
    Integrable (fun ω => inner ℂ (h ω) (G ω)) physicalSphereMeasure := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  apply (hh.norm.const_mul (max B 0)).mono'
    (hh.aestronglyMeasurable.inner hG.aestronglyMeasurable)
  filter_upwards [] with ω
  exact (norm_inner_le_norm _ _).trans (by
    calc
      ‖h ω‖ * ‖G ω‖ ≤ ‖h ω‖ * max B 0 :=
        mul_le_mul_of_nonneg_left ((hB ω (mem_univ _)).trans (le_max_left B 0))
          (norm_nonneg (h ω))
      _ = max B 0 * ‖h ω‖ := mul_comm _ _)

private theorem continuous_sphere_pairing (h : PhysicalUnitSphere → ℂ)
    (hh : Integrable h physicalSphereMeasure) (G : ℝ → PhysicalUnitSphere → ℂ)
    (hG : Continuous (Function.uncurry G)) :
    Continuous (fun r => ∫ ω, inner ℂ (h ω) (G r ω) ∂physicalSphereMeasure) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hG.continuousOn : ContinuousOn (Function.uncurry G) (Icc (r - 1) (r + 1) ×ˢ univ))
  apply continuousAt_of_dominated
    (bound := fun ω => max B 0 * ‖h ω‖)
    (Eventually.of_forall (fun t => hh.aestronglyMeasurable.inner
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    ?_ (hh.norm.const_mul _) ?_
  · filter_upwards [Ioo_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1)] with t ht
    filter_upwards [] with ω
    exact (norm_inner_le_norm _ _).trans (by
      calc
        ‖h ω‖ * ‖G t ω‖ ≤ ‖h ω‖ * max B 0 :=
          mul_le_mul_of_nonneg_left
            ((hB (t, ω) ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩).trans (le_max_left B 0))
            (norm_nonneg (h ω))
        _ = max B 0 * ‖h ω‖ := mul_comm _ _)
  · exact Eventually.of_forall (fun ω => continuousAt_const.inner
      (hG.comp (continuous_id.prodMk continuous_const)).continuousAt)

private theorem hasDerivAt_sphere_pairing (h : PhysicalUnitSphere → ℂ)
    (hh : Integrable h physicalSphereMeasure) (G Gd : ℝ → PhysicalUnitSphere → ℂ)
    (hG : Continuous (Function.uncurry G)) (hGd : Continuous (Function.uncurry Gd))
    (hd : ∀ r ω, HasDerivAt (fun t => G t ω) (Gd r ω) r) (r : ℝ) :
    HasDerivAt (fun t => ∫ ω, inner ℂ (h ω) (G t ω) ∂physicalSphereMeasure)
      (∫ ω, inner ℂ (h ω) (Gd r ω) ∂physicalSphereMeasure) r := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hGd.continuousOn : ContinuousOn (Function.uncurry Gd) (Icc (r - 1) (r + 1) ×ˢ univ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t ω => inner ℂ (h ω) (G t ω))
    (F' := fun t ω => inner ℂ (h ω) (Gd t ω))
    (bound := fun ω => max B 0 * ‖h ω‖)
    (Ioo_mem_nhds (by linarith : r - 1 < r) (by linarith : r < r + 1))
    (Eventually.of_forall (fun t => hh.aestronglyMeasurable.inner
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    (integrable_sphere_pairing h (G r) hh (hG.comp (continuous_const.prodMk continuous_id)))
    (hh.aestronglyMeasurable.inner
      (hGd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall (fun ω t ht => (norm_inner_le_norm _ _).trans (by
      calc
        ‖h ω‖ * ‖Gd t ω‖ ≤ ‖h ω‖ * max B 0 :=
          mul_le_mul_of_nonneg_left
            ((hB (t, ω) ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩).trans (le_max_left B 0))
            (norm_nonneg (h ω))
        _ = max B 0 * ‖h ω‖ := mul_comm _ _)))
    (hh.norm.const_mul _) (Eventually.of_forall (fun ω t _ =>
      ((innerSL ℂ (h ω)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ω)))).2

/-- The first derivative of the angular component is the angular component
of the directional radial derivative. -/
theorem hasDerivAt_homogeneousAngularProjection (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a k) (r : ℝ) :
    HasDerivAt (homogeneousAngularProjection a k ha ha1 hk h u)
      (∫ ω, inner ℂ (h ω)
        (fderiv ℝ (homogeneousPhysicalCLM a k ha ha1 hk u) (r • ω.1) ω.1)
        ∂physicalSphereMeasure) r := by
  let f : E → ℂ := homogeneousPhysicalCLM a k ha ha1 hk u
  have hf : ContDiff ℝ 2 f := contDiff_homogeneousPhysical a k ha ha1 hk u
  have hfd : Continuous (fderiv ℝ f) :=
    ((contDiff_one_iff_fderiv.mp (hf.of_le (by norm_num))).2)
  apply hasDerivAt_sphere_pairing h (hh.integrable (by norm_num))
    (fun r ω => f (r • ω.1)) (fun r ω => fderiv ℝ f (r • ω.1) ω.1)
  · exact hf.continuous.comp (continuous_fst.smul continuous_snd.subtype_val)
  · exact (hfd.comp (continuous_fst.smul continuous_snd.subtype_val)).clm_apply continuous_snd.subtype_val
  · intro t ω
    have hline : HasDerivAt (fun s : ℝ => s • ω.1) ω.1 t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const ω.1
    simpa only [Function.comp_def] using
      (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline

/-- Every angular coefficient of an actual Y vector is C² in the radius.
No spherical harmonic equation is needed for this regularity. -/
theorem contDiff_homogeneousAngularProjection (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a k) :
    ContDiff ℝ 2 (homogeneousAngularProjection a k ha ha1 hk h u) := by
  let f : E → ℂ := homogeneousPhysicalCLM a k ha ha1 hk u
  let G₁ : ℝ → PhysicalUnitSphere → ℂ := fun r ω => fderiv ℝ f (r • ω.1) ω.1
  let G₂ : ℝ → PhysicalUnitSphere → ℂ := fun r ω =>
    fderiv ℝ (fderiv ℝ f) (r • ω.1) ω.1 ω.1
  have hf : ContDiff ℝ 2 f := contDiff_homogeneousPhysical a k ha ha1 hk u
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hffd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (contDiff_one_iff_fderiv.mp hfd).2
  have hG₁ : Continuous (Function.uncurry G₁) :=
    (hfd.continuous.comp (continuous_fst.smul continuous_snd.subtype_val)).clm_apply
      continuous_snd.subtype_val
  have hG₂ : Continuous (Function.uncurry G₂) :=
    ((hffd.comp (continuous_fst.smul continuous_snd.subtype_val)).clm_apply
      continuous_snd.subtype_val).clm_apply continuous_snd.subtype_val
  have hd (r : ℝ) := hasDerivAt_homogeneousAngularProjection a k ha ha1 hk h hh u r
  have hd₁ (r : ℝ) : HasDerivAt
      (fun t => ∫ ω, inner ℂ (h ω) (G₁ t ω) ∂physicalSphereMeasure)
      (∫ ω, inner ℂ (h ω) (G₂ r ω) ∂physicalSphereMeasure) r := by
    apply hasDerivAt_sphere_pairing h (hh.integrable (by norm_num)) G₁ G₂ hG₁ hG₂
    intro t ω
    have hline : HasDerivAt (fun s : ℝ => s • ω.1) ω.1 t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const ω.1
    have he : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • ω.1))
        (fderiv ℝ (fderiv ℝ f) (t • ω.1) ω.1) t := by
      simpa only [Function.comp_def] using
        (hfd.differentiable (by norm_num) (t • ω.1)).hasFDerivAt.comp_hasDerivAt t hline
    change HasDerivAt (fun s : ℝ => (fderiv ℝ f (s • ω.1)) ω.1)
      ((fderiv ℝ (fderiv ℝ f) (t • ω.1) ω.1) ω.1) t
    exact (ContinuousLinearMap.apply ℝ ℂ ω.1).hasFDerivAt.comp_hasDerivAt t he
  have hderiv : deriv (homogeneousAngularProjection a k ha ha1 hk h u) =
      fun t => ∫ ω, inner ℂ (h ω) (G₁ t ω) ∂physicalSphereMeasure :=
    funext (fun r => (hd r).deriv)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r => (hd r).differentiableAt, by simp, ?_⟩
  rw [hderiv, contDiff_one_iff_deriv]
  refine ⟨fun r => (hd₁ r).differentiableAt, ?_⟩
  have he : deriv (fun t => ∫ ω, inner ℂ (h ω) (G₁ t ω) ∂physicalSphereMeasure) =
      fun t => ∫ ω, inner ℂ (h ω) (G₂ t ω) ∂physicalSphereMeasure :=
    funext (fun r => (hd₁ r).deriv)
  rw [he]
  exact continuous_sphere_pairing h (hh.integrable (by norm_num)) G₂ hG₂

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Green kernel solves the twelve-dimensional Poisson equation. -/

open MeasureTheory Set Filter Topology intervalIntegral
namespace DefocusingNLS

theorem radialAverage_zero (f : ℝ → ℝ) : radialAverage f 0=f 0/12 := by
  simp only [radialAverage,zero_mul,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowLogarithm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The slow outgoing jet gives the actual physical logarithmic derivative. -/

namespace DefocusingNLS

theorem normalizedSlowFirst_cancel (q : ℂ) (x : ℂ) (hx : x ≠ 0) :
    -2*q*normalizedSlowSolution q 6 x+2*x*normalizedSlowFirst q 6 x=
      2*x*x^q*deriv (regularizedSlowSolution q 6) x := by
  have he : x^(q-1)*x=x^q := by
    calc
      _ = x^(q-1)*x^(1 : ℂ) := by rw [Complex.cpow_one]
      _ = x^((q-1)+1) := (Complex.cpow_add _ _ hx).symm
      _ = _ := by congr 1; ring
  unfold normalizedSlowSolution normalizedSlowFirst
  calc
    _ = 2*q*regularizedSlowSolution q 6 x*(x^(q-1)*x-x^q)+
        2*x*x^q*deriv (regularizedSlowSolution q 6) x := by ring
    _ = _ := by rw [he,sub_self,mul_zero,zero_add]

theorem radialFreeSlow_physical_log (b r : ℝ) (hr : 0 < r) (m : ℂ)
    (hv : (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1 ≠ 0) :
    ((2*Complex.I*(b : ℂ))*(radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1+
      (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).2)/
        ((r : ℂ)*(radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1)=
      radialFreeLog b r := by
  let q := -Complex.I*(b : ℂ)
  let x := freeRadialArgument r
  have hx : x ≠ 0 := Complex.slitPlane_ne_zero (freeRadialArgument_mem_slit hr)
  have he : Real.exp (2*Real.log r)=r^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hr]
    ring
  have harg : radialFreeSlowArgument (Real.log r)=x := by
    simp only [radialFreeSlowArgument,x,freeRadialArgument,he]
  change m*normalizedSlowSolution q 6 (radialFreeSlowArgument (Real.log r)) ≠ 0 at hv
  rw [harg] at hv
  have hm : m ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hH : regularizedSlowSolution q 6 x ≠ 0 :=
    (mul_ne_zero_iff.mp (show x^q*regularizedSlowSolution q 6 x ≠ 0 from
      (mul_ne_zero_iff.mp hv).2)).2
  have hp : x^q ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2).1
  have hnum : (2*Complex.I*(b : ℂ))*(m*normalizedSlowSolution q 6 x)+
      m*(2*x*normalizedSlowFirst q 6 x)=
      m*(2*x*x^q*deriv (regularizedSlowSolution q 6) x) := by
    calc
      _ = m*(-2*q*normalizedSlowSolution q 6 x+2*x*normalizedSlowFirst q 6 x) := by
        dsimp [q] <;> ring
      _ = _ := by rw [normalizedSlowFirst_cancel q x hx]
  have htan : 2*x=(r : ℂ)*freeRadialTangent r := by
    dsimp [x,freeRadialArgument,freeRadialTangent]
    push_cast
    ring
  change ((2*Complex.I*(b : ℂ))*radialFreeSlowValue q m (Real.log r)+
    radialFreeSlowVelocity q m (Real.log r))/((r : ℂ)*radialFreeSlowValue q m (Real.log r))=_
  unfold radialFreeSlowValue radialFreeSlowVelocity
  rw [harg,hnum]
  rw [radialFreeLog,(radialFreeRaw_hasDerivAt b r hr).deriv]
  change (m*(2*x*x^q*deriv (regularizedSlowSolution q 6) x))/
      ((r : ℂ)*(m*(x^q*regularizedSlowSolution q 6 x)))=
    freeRadialTangent r*deriv (regularizedSlowSolution q 6) x/regularizedSlowSolution q 6 x
  rw [htan]
  field_simp [hm,hp,hH,Complex.ofReal_ne_zero.mpr hr.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual radial velocity obeys the amplitude-divergence equation. -/

namespace DefocusingNLS

theorem radialVelocity_origin (c : ℝ) (A : ℝ → ℝ) : radialVelocity c A 0=0 := by
  simp only [radialVelocity,zero_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerAverage
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner profile obeys the regular complex derivative integral. -/

open Set
namespace DefocusingNLS

theorem radialShootingInner_derivative_zero (n : ℕ) (w : RadialShootingDisk) :
    deriv (radialShootingInnerComplex n w) 0=0 := by
  have hH := radialShootingInnerAmplitude_spec n w
  have hh := radial_coupled_polar_deriv (radialShootingInnerData n w)
    (radialShootingInnerAmplitude n w) hH 0
    ⟨le_rfl,by rw [radialShootingInnerData_R]; linarith [innerBoundaryRadius_bounds.1]⟩
  rw [radialShootingInnerData_R] at hh
  change deriv (radialShootingInnerComplex n w) 0=_ at hh
  rw [hh]
  simp [radialPolarSlope,hH.2.2.2.1.deriv,radialPhaseSpeed,radialVelocity]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTestCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cartesian calculus for a radial test times a spherical harmonic

The degree-zero extension of the spherical harmonic is kept explicit:
its Euler derivative is zero and its Cartesian Laplacian is the spherical
eigenvalue divided by the squared radius. All formulas are local away from zero.
-/

open Set Filter Topology
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem second_directional_complex_mul_at (f g : E → ℂ) (x v : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ 2 (fun y => f y * g y) x ![v, v] =
      f x * iteratedFDeriv ℝ 2 g x ![v, v] +
      g x * iteratedFDeriv ℝ 2 f x ![v, v] +
      2 * (fderiv ℝ f x v * fderiv ℝ g x v) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfv : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
    hdf.clm_apply (differentiableAt_const v)
  have hgv : DifferentiableAt ℝ (fun y => fderiv ℝ g y v) x :=
    hdg.clm_apply (differentiableAt_const v)
  have hfg : (fun y => fderiv ℝ (fun z => f z * g z) y v) =ᶠ[𝓝 x]
      (fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    rw [fderiv_fun_mul (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have h₁ : DifferentiableAt ℝ (fun y => f y * fderiv ℝ g y v) x :=
    (hf.differentiableAt (by norm_num)).mul hgv
  have h₂ : DifferentiableAt ℝ (fun y => g y * fderiv ℝ f y v) x :=
    (hg.differentiableAt (by norm_num)).mul hfv
  rw [radial_second_directional_eq _ x v (hf.mul hg), hfg.fderiv_eq,
    fderiv_fun_add h₁ h₂,
    fderiv_fun_mul (hf.differentiableAt (by norm_num)) hgv,
    fderiv_fun_mul (hg.differentiableAt (by norm_num)) hfv,
    radial_second_directional_eq f x v hf, radial_second_directional_eq g x v hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem laplacian_complex_mul_at (f g : E → ℂ) (x : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y * g y) x = f x * Δ g x + g x * Δ f x +
      2 * ∑ j : Fin 12, fderiv ℝ f x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) *
        fderiv ℝ g x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  simp_rw [second_directional_complex_mul_at f g x _ hf hg]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem radial_basis_derivative_contraction (Y : E → ℂ) (x : E) :
    (∑ j : Fin 12, (inner ℝ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
      fderiv ℝ Y x ((EuclideanSpace.basisFun (Fin 12) ℝ) j)) = fderiv ℝ Y x x := by
  have he := congrArg (fderiv ℝ Y x) ((EuclideanSpace.basisFun (Fin 12) ℝ).sum_repr' x)
  simpa only [map_sum, map_smul, Complex.real_smul, real_inner_comm] using he

/-- The Laplacian of a squared-radius test times a degree-zero harmonic
extension. Here λ is the spherical eigenvalue ell(ell+10). -/
theorem radialSquare_harmonic_test_laplacian (q : ℝ → ℂ) (Y : E → ℂ)
    (x : E) (lam : ℂ) (hq : ContDiffAt ℝ 2 q (‖x‖ ^ 2))
    (hY : ContDiffAt ℝ 2 Y x) (hEuler : fderiv ℝ Y x x = 0)
    (hEigen : Δ Y x = -(lam / (‖x‖ ^ 2 : ℝ)) * Y x) :
    Δ (fun y : E => q (‖y‖ ^ 2) * Y y) x =
      (((4 * ‖x‖ ^ 2 : ℝ) : ℂ) * deriv (deriv q) (‖x‖ ^ 2) +
        24 * deriv q (‖x‖ ^ 2) - lam / (‖x‖ ^ 2 : ℝ) * q (‖x‖ ^ 2)) * Y x := by
  have hr : ContDiffAt ℝ 2 (fun y : E => q (‖y‖ ^ 2)) x :=
    hq.comp x (contDiff_norm_sq ℝ).contDiffAt
  rw [laplacian_complex_mul_at _ Y x hr hY, radialSquareLift_laplacian q x hq, hEigen]
  simp_rw [radialSquareLift_fderiv q x _ (hq.differentiableAt (by norm_num))]
  have hs : (∑ j : Fin 12,
      (((2 * inner ℝ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℝ) : ℂ) *
        deriv q (‖x‖ ^ 2)) * fderiv ℝ Y x ((EuclideanSpace.basisFun (Fin 12) ℝ) j)) = 0 := by
    calc
      _ = (2 * deriv q (‖x‖ ^ 2)) * ∑ j : Fin 12,
          (inner ℝ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
            fderiv ℝ Y x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      _ = 0 := by rw [radial_basis_derivative_contraction, hEuler, mul_zero]
  rw [hs]
  ring

/-- Constancy on positive rays gives the zero Euler derivative used above. -/
theorem zero_euler_of_ray_constant (Y : E → ℂ) (x : E)
    (hY : DifferentiableAt ℝ Y x)
    (hRay : ∀ t : ℝ, 0 < t → Y (t • x) = Y x) : fderiv ℝ Y x x = 0 := by
  have hline : HasDerivAt (fun t : ℝ => Y (t • x)) (fderiv ℝ Y x x) 1 := by
    have hy : HasFDerivAt Y (fderiv ℝ Y x) ((1 : ℝ) • x) := by
      simpa only [one_smul] using hY.hasFDerivAt
    simpa only [Function.comp_def, id_eq, one_smul] using hy.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have he : (fun t : ℝ => Y (t • x)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => Y x) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hRay t ht
  exact hline.unique ((hasDerivAt_const (1 : ℝ) (Y x)).congr_of_eventuallyEq he)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousClassicalGreen
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact-test Green identity for the actual C² physical realization

The physical function need not decay or have globally integrable derivatives:
every integrand is localized by the compactly supported smooth test.
-/

open MeasureTheory Set Filter Topology
open scoped SchwartzMap LineDeriv Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_laplacian_of_contDiff_two (F : E → ℂ) (hF : ContDiff ℝ 2 F) :
    Continuous (Δ F) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  exact continuous_finsetSum _ (fun j _ =>
    (hF.continuous_iteratedFDeriv (by norm_num)).eval_const
      ![(EuclideanSpace.basisFun (Fin 12) ℝ) j, (EuclideanSpace.basisFun (Fin 12) ℝ) j])

theorem hasCompactSupport_laplacian (F : E → ℂ) (hc : HasCompactSupport F) :
    HasCompactSupport (Δ F) := by
  apply hc.mono'
  intro x hx
  by_contra hnot
  have he : F =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hl := InnerProductSpace.laplacian_congr_nhds he
  have hz : Δ F x = 0 := by
    simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply] using hl.eq_of_nhds
  exact hx hz

private theorem compactSchwartz_mul_continuous (ψ : 𝓢(E, ℂ))
    (hc : HasCompactSupport ψ) (F : E → ℂ) (hF : Continuous F) :
    Integrable (fun x => ψ x * F x) :=
  (ψ.continuous.mul hF).integrable_of_hasCompactSupport hc.mul_right

theorem compactTest_second_directional_green (ψ : 𝓢(E, ℂ))
    (hc : HasCompactSupport ψ) (F : E → ℂ) (hF : ContDiff ℝ 2 F) (v : E) :
    (∫ x : E, ψ x * iteratedFDeriv ℝ 2 F x ![v, v]) =
      ∫ x : E, iteratedFDeriv ℝ 2 ψ x ![v, v] * F x := by
  let ψ₁ : 𝓢(E, ℂ) := ∂_{v} ψ
  let ψ₂ : 𝓢(E, ℂ) := ∂_{v} ψ₁
  let F₁ : E → ℂ := fun x => fderiv ℝ F x v
  have hc₁ : HasCompactSupport ψ₁ := hc.of_isClosed_subset isClosed_closure
    (SchwartzMap.tsupport_lineDerivOp_subset v ψ)
  have hc₂ : HasCompactSupport ψ₂ := hc₁.of_isClosed_subset isClosed_closure
    (SchwartzMap.tsupport_lineDerivOp_subset v ψ₁)
  have hfd : ContDiff ℝ 1 (fderiv ℝ F) := (contDiff_succ_iff_fderiv.mp hF).2.2
  have hF₁ : ContDiff ℝ 1 F₁ := hfd.clm_apply contDiff_const
  have hF₂ : Continuous (fun x => fderiv ℝ F₁ x v) :=
    (contDiff_one_iff_fderiv.mp hF₁).2.clm_apply continuous_const
  have hψ₁ (x : E) : ψ₁ x = fderiv ℝ ψ x v :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv v ψ x
  have hψ₂ (x : E) : ψ₂ x = fderiv ℝ ψ₁ x v :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv v ψ₁ x
  have hfirst : (∫ x : E, ψ x * fderiv ℝ F₁ x v) =
      -(∫ x : E, ψ₁ x * F₁ x) := by
    simpa only [← hψ₁] using
      (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := fun x => ψ x) (g := F₁) (v := v)
        (by simpa only [← hψ₁] using compactSchwartz_mul_continuous ψ₁ hc₁ F₁ hF₁.continuous)
        (compactSchwartz_mul_continuous ψ hc _ hF₂)
        (compactSchwartz_mul_continuous ψ hc F₁ hF₁.continuous)
        (fun x _ => ψ.differentiableAt)
        (fun x _ => hF₁.differentiable one_ne_zero x))
  have hsecond : (∫ x : E, ψ₁ x * F₁ x) = -(∫ x : E, ψ₂ x * F x) := by
    simpa only [F₁, ← hψ₂] using
      (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := fun x => ψ₁ x) (g := F) (v := v)
        (by simpa only [← hψ₂] using compactSchwartz_mul_continuous ψ₂ hc₂ F hF.continuous)
        (compactSchwartz_mul_continuous ψ₁ hc₁ F₁ hF₁.continuous)
        (compactSchwartz_mul_continuous ψ₁ hc₁ F hF.continuous)
        (fun x _ => ψ₁.differentiableAt)
        (fun x _ => hF.differentiable (by norm_num) x))
  have hleft (x : E) : iteratedFDeriv ℝ 2 F x ![v, v] = fderiv ℝ F₁ x v :=
    radial_second_directional_eq F x v hF.contDiffAt
  have hright (x : E) : iteratedFDeriv ℝ 2 ψ x ![v, v] = ψ₂ x := by
    rw [radial_second_directional_eq ψ x v (ψ.smooth 2).contDiffAt, hψ₂]
    congr 2
  simp_rw [hleft, hright]
  rw [hfirst, hsecond, neg_neg]

/-- Green's identity against a compact smooth test, for a globally C²
physical function with no additional integrability hypothesis. -/
theorem compactTest_laplacian_green (ψ : 𝓢(E, ℂ))
    (hc : HasCompactSupport ψ) (F : E → ℂ) (hF : ContDiff ℝ 2 F) :
    (∫ x : E, ψ x * Δ F x) = ∫ x : E, Δ (fun y => ψ y) x * F x := by
  let e := EuclideanSpace.basisFun (Fin 12) ℝ
  have hli (j : Fin 12) : Integrable (fun x : E =>
      ψ x * iteratedFDeriv ℝ 2 F x ![e j, e j]) := by
    apply compactSchwartz_mul_continuous ψ hc
    exact (hF.continuous_iteratedFDeriv (by norm_num)).eval_const ![e j, e j]
  have hri (j : Fin 12) : Integrable (fun x : E =>
      iteratedFDeriv ℝ 2 ψ x ![e j, e j] * F x) := by
    let ψ₂ : 𝓢(E, ℂ) := ∂_{e j} (∂_{e j} ψ)
    have hc₁ : HasCompactSupport (∂_{e j} ψ : 𝓢(E, ℂ)) :=
      hc.of_isClosed_subset isClosed_closure (SchwartzMap.tsupport_lineDerivOp_subset (e j) ψ)
    have hc₂ : HasCompactSupport ψ₂ := hc₁.of_isClosed_subset isClosed_closure
      (SchwartzMap.tsupport_lineDerivOp_subset (e j) (∂_{e j} ψ))
    have heq (x : E) : iteratedFDeriv ℝ 2 ψ x ![e j, e j] = ψ₂ x := by
      exact (SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
        (m := ![e j, e j]) (f := ψ) (x := x)).symm
    simp_rw [heq]
    exact compactSchwartz_mul_continuous ψ₂ hc₂ F hF.continuous
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => hli j), integral_finsetSum _ (fun j _ => hri j)]
  exact Finset.sum_congr rfl (fun j _ => compactTest_second_directional_green ψ hc F hF (e j))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicWeakLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.positiveRadiusExtension_coe _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The angular projection of the classical Laplacian, in weak radial form

The only angular assumptions are the explicit degree-zero homogeneity and
spherical Laplacian eigenfunction identities. The function being projected
is an arbitrary C² Cartesian function.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem integral_eq_polar_iterated (G : E → ℂ) (hG : Integrable G) :
    (∫ x : E, G x) = ∫ r : PhysicalPositiveRadius,
      (∫ z : PhysicalUnitSphere, G (r.1 • z.1) ∂physicalSphereMeasure)
        ∂physicalRadiusMeasure := by
  have hm : AEStronglyMeasurable G
      (Measure.map physicalPolarPoint physicalPolarMeasure) := by
    rw [measurePreserving_physicalPolarPoint.map_eq]
    exact hG.aestronglyMeasurable
  have he := integral_map measurePreserving_physicalPolarPoint.measurable.aemeasurable hm
  rw [measurePreserving_physicalPolarPoint.map_eq] at he
  rw [he]
  exact integral_prod_symm _
    (measurePreserving_physicalPolarPoint.integrable_comp_of_integrable hG)

/-- The weak radial Laplacian identity in dimension twelve. Squared-radius
tests suffice locally, and avoid any artificial derivative at the origin. -/
theorem harmonicAngularCoefficient_weak_laplacian
    (Y F : E → ℂ) (lam : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(lam / (‖x‖ ^ 2 : ℝ)) * Y x)
    (hF : ContDiff ℝ 2 F)
    (ψ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    (∫ r : PhysicalPositiveRadius, ψ (r.1 ^ 2) *
      harmonicAngularCoefficient Y (Δ F) r ∂physicalRadiusMeasure) =
    ∫ r : PhysicalPositiveRadius,
      (((4 * r.1 ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) (r.1 ^ 2) +
        24 * deriv ψ (r.1 ^ 2) - lam / (r.1 ^ 2 : ℝ) * ψ (r.1 ^ 2)) *
      harmonicAngularCoefficient Y F r ∂physicalRadiusMeasure := by
  let T : 𝓢(E, ℂ) := squaredHarmonicSchwartz ψ Y hc hs hY
  have hT : HasCompactSupport T := squaredHarmonicTest_hasCompactSupport ψ hc Y
  have hiL : Integrable (fun x : E => T x * Δ F x) :=
    (T.continuous.mul (continuous_laplacian_of_contDiff_two F hF)).integrable_of_hasCompactSupport
      hT.mul_right
  have hiR : Integrable (fun x : E => Δ (fun y => T y) x * F x) :=
    ((continuous_laplacian_of_contDiff_two T (T.smooth 2)).mul hF.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian T hT).mul_right
  have hn (r : PhysicalPositiveRadius) (z : PhysicalUnitSphere) : ‖r.1 • z.1‖ = r.1 := by
    have hz : ‖z.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hz, mul_one]
  have hleft (r : PhysicalPositiveRadius) :
      (∫ z : PhysicalUnitSphere, T (r.1 • z.1) * Δ F (r.1 • z.1) ∂physicalSphereMeasure) =
        ψ (r.1 ^ 2) * harmonicAngularCoefficient Y (Δ F) r := by
    rw [harmonicAngularCoefficient, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    change ψ (‖r.1 • z.1‖ ^ 2) * Y (r.1 • z.1) * Δ F (r.1 • z.1) = _
    rw [hn, hRay z.1 r.1 r.2, mul_assoc]
  have hright (r : PhysicalPositiveRadius) :
      (∫ z : PhysicalUnitSphere, Δ (fun y => T y) (r.1 • z.1) * F (r.1 • z.1)
        ∂physicalSphereMeasure) =
      (((4 * r.1 ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) (r.1 ^ 2) +
        24 * deriv ψ (r.1 ^ 2) - lam / (r.1 ^ 2 : ℝ) * ψ (r.1 ^ 2)) *
        harmonicAngularCoefficient Y F r := by
    rw [harmonicAngularCoefficient, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    have hx : r.1 • z.1 ≠ 0 := by
      intro hz
      have := hn r z
      rw [hz, norm_zero] at this
      exact r.2.ne' this.symm
    change Δ (fun y : E => ψ (‖y‖ ^ 2) * Y y) (r.1 • z.1) * F (r.1 • z.1) = _
    rw [radialSquare_harmonic_test_laplacian ψ Y _ lam (ψ.smooth 2).contDiffAt
      ((hY _ hx).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (zero_euler_of_ray_constant Y _ ((hY _ hx).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
        (hRay _)) (hEigen _ hx), hn, hRay z.1 r.1 r.2, mul_assoc]
  calc
    _ = ∫ x : E, T x * Δ F x := by
      rw [integral_eq_polar_iterated _ hiL]
      exact integral_congr_ae (Eventually.of_forall fun r => (hleft r).symm)
    _ = ∫ x : E, Δ (fun y => T y) x * F x := compactTest_laplacian_green T hT F hF
    _ = _ := by
      rw [integral_eq_polar_iterated _ hiR]
      exact integral_congr_ae (Eventually.of_forall hright)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialSquareTest
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Every annular test is a smooth test of the squared radius

The scalar test vanishes near zero, so its square-root pullback is smooth
on the whole line. This removes the squared-radius restriction in the
Cartesian-to-radial weak Laplacian identity.
-/

open Set Filter Topology
open scoped ContDiff SchwartzMap

namespace DefocusingNLS

theorem tsupport_radialSquarePullback (φ : 𝓢(ℝ, ℂ))
    (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    tsupport (radialSquarePullback φ) ⊆ Ioi (0 : ℝ) := by
  intro s hs'
  have hmem : Real.sqrt s ∈ tsupport φ :=
    tsupport_comp_subset_preimage φ Real.continuous_sqrt hs'
  exact Real.sqrt_pos.mp (hs hmem)

theorem radialSquareSchwartz_square (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ))
    (r : ℝ) (hr : 0 < r) : radialSquareSchwartz φ hc hs (r ^ 2) = φ r := by
  simp only [radialSquareSchwartz_apply, Real.sqrt_sq hr.le]

/-- Exact derivative conversion, without dividing at the origin. -/
theorem radialSquareSchwartz_derivatives (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ))
    (r : ℝ) (hr : 0 < r) :
    deriv φ r = ((2 * r : ℝ) : ℂ) * deriv (radialSquareSchwartz φ hc hs) (r ^ 2) ∧
    deriv (deriv φ) r = ((4 * r ^ 2 : ℝ) : ℂ) *
      deriv (deriv (radialSquareSchwartz φ hc hs)) (r ^ 2) +
        2 * deriv (radialSquareSchwartz φ hc hs) (r ^ 2) := by
  let ψ := radialSquareSchwartz φ hc hs
  have hq : ContDiffAt ℝ 2 ψ (r ^ 2) := (ψ.smooth 2).contDiffAt
  have he : (fun s : ℝ => ψ (s ^ 2)) =ᶠ[𝓝 r] φ := by
    filter_upwards [Ioi_mem_nhds hr] with s hs'
    exact radialSquareSchwartz_square φ hc hs s hs'
  constructor
  · rw [← he.deriv_eq]
    have h := hq.differentiableAt (by norm_num) |>.hasDerivAt
    simpa [Function.comp_def, Complex.real_smul] using
      (h.scomp (h := fun s : ℝ => s ^ 2) r ((hasDerivAt_id r).pow 2)).deriv
  · have h := iteratedDeriv_scomp_two (g := ψ) (f := fun s : ℝ => s ^ 2)
      (x := r) hq (contDiffAt_id.pow 2)
    have hfirst : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by
      funext s
      simp
    have hsecond : deriv (deriv (fun s : ℝ => s ^ 2)) r = 2 := by
      rw [hfirst]
      simpa only [mul_one, id_eq] using ((hasDerivAt_id r).const_mul 2).deriv
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at h
    rw [hsecond, hfirst] at h
    rw [← he.deriv.deriv_eq, h]
    simp only [Complex.real_smul]
    push_cast
    ring

theorem radialSquareSchwartz_laplacian_test (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ))
    (lam : ℂ) (r : ℝ) (hr : 0 < r) :
    ((4 * r ^ 2 : ℝ) : ℂ) * deriv (deriv (radialSquareSchwartz φ hc hs)) (r ^ 2) +
      24 * deriv (radialSquareSchwartz φ hc hs) (r ^ 2) -
      lam / (r ^ 2 : ℝ) * radialSquareSchwartz φ hc hs (r ^ 2) =
    deriv (deriv φ) r + ((11 / r : ℝ) : ℂ) * deriv φ r -
      lam / (r ^ 2 : ℝ) * φ r := by
  obtain ⟨hfirst, hsecond⟩ := radialSquareSchwartz_derivatives φ hc hs r hr
  rw [radialSquareSchwartz_square φ hc hs r hr, hfirst, hsecond]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicAnnularTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Arbitrary annular tests for the projected Laplacian -/

open Set MeasureTheory
open scoped ContDiff SchwartzMap Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem harmonicAngularCoefficient_annular_laplacian
    (Y F : E → ℂ) (lam : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(lam / (‖x‖ ^ 2 : ℝ)) * Y x)
    (hF : ContDiff ℝ 2 F)
    (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    (∫ r : PhysicalPositiveRadius, φ r * harmonicAngularCoefficient Y (Δ F) r
      ∂physicalRadiusMeasure) =
    ∫ r : PhysicalPositiveRadius,
      (deriv (deriv φ) r + ((11 / r.1 : ℝ) : ℂ) * deriv φ r -
        lam / (r.1 ^ 2 : ℝ) * φ r) * harmonicAngularCoefficient Y F r
      ∂physicalRadiusMeasure := by
  let ψ := radialSquareSchwartz φ hc hs
  have hψc : HasCompactSupport ψ := radialSquarePullback_hasCompactSupport φ hc hs
  have hψs : tsupport ψ ⊆ Ioi (0 : ℝ) := tsupport_radialSquarePullback φ hs
  have h := harmonicAngularCoefficient_weak_laplacian Y F lam hY hRay hEigen hF
    ψ hψc hψs
  calc
    _ = ∫ r : PhysicalPositiveRadius, ψ (r.1 ^ 2) *
        harmonicAngularCoefficient Y (Δ F) r ∂physicalRadiusMeasure := by
      apply integral_congr_ae
      filter_upwards [] with r
      rw [radialSquareSchwartz_square φ hc hs r.1 r.2]
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with r
      rw [radialSquareSchwartz_laplacian_test φ hc hs lam r.1 r.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAngularL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Angular projection preserves the radial L² condition

This applies to every square-integrable angular test, hence in particular
to each normalized spherical harmonic.  No angular eigenfunction equation
is assumed or used by the measure-theoretic estimate.
-/

open MeasureTheory

namespace DefocusingNLS

private theorem norm_sq_toLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := real_inner_self_eq_norm_sq (hf.toLp f)
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Cauchy--Schwarz in the angular variable, with its exact L² constant. -/
theorem angular_integral_norm_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h f : α → ℂ) (hh : MemLp h 2 μ) (hf : MemLp f 2 μ) :
    ‖∫ x, inner ℂ (h x) (f x) ∂μ‖ ^ 2 ≤
      (∫ x, ‖h x‖ ^ 2 ∂μ) * (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have heq : (∫ x, inner ℂ (h x) (f x) ∂μ) =
      inner ℂ (hh.toLp h) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp, hf.coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [heq, ← norm_sq_toLp μ h hh, ← norm_sq_toLp μ f hf]
  calc
    _ ≤ (‖hh.toLp h‖ * ‖hf.toLp f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = _ := by ring

/-- A fixed L² angular projection of an L² polar field is in L²(r^11 dr). -/
theorem memLp_angularProjection (h : PhysicalUnitSphere → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure)
    (F : PhysicalUnitSphere × PhysicalPositiveRadius → ℂ)
    (hF : MemLp F 2 physicalPolarMeasure) :
    MemLp (fun r => ∫ ω, inner ℂ (h ω) (F (ω, r)) ∂physicalSphereMeasure)
      2 physicalRadiusMeasure := by
  have hsq : Integrable (fun p => ‖F p‖ ^ 2) physicalPolarMeasure :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hmeas : AEStronglyMeasurable
      (fun p : PhysicalUnitSphere × PhysicalPositiveRadius =>
        inner ℂ (h p.1) (F p)) physicalPolarMeasure :=
    hh.aestronglyMeasurable.comp_fst.inner hF.aestronglyMeasurable
  have hproj := hmeas.prod_swap.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hproj).mpr
  apply (hsq.integral_norm_prod_right.const_mul
    (∫ ω, ‖h ω‖ ^ 2 ∂physicalSphereMeasure)).mono'
  · exact hproj.norm.pow 2
  filter_upwards [hF.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae] with r hmr hir
  have hr : MemLp (fun ω => F (ω, r)) 2 physicalSphereMeasure :=
    (memLp_two_iff_integrable_sq_norm hmr).mpr hir
  simpa only [Function.comp_def, Prod.swap_prod_mk, Real.norm_eq_abs, abs_pow, abs_norm, Pi.pow_apply,
    Real.norm_of_nonneg (sq_nonneg _)] using
    angular_integral_norm_sq_le physicalSphereMeasure h (fun ω => F (ω, r)) hh hr

/-- The angular component of each completed Cartesian top derivative satisfies
exactly the radial weighted L² condition used in spectral exclusion. -/
theorem homogeneousPolarDerivative_angular_memLp (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a N) :
    MemLp (fun r => ∫ ω, inner ℂ (h ω)
      (homogeneousPolarDerivative a N ha ha1 hk j u (ω, r)) ∂physicalSphereMeasure)
      2 physicalRadiusMeasure :=
  memLp_angularProjection h hh _ (Lp.memLp _)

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

/-- Remove the polar density: this is exactly square integrability with
respect to r^11 dr, on the positive real half-line. -/
theorem radial_weighted_integrable_of_memLp (f : ℝ → ℂ)
    (hf : MemLp (fun r : PhysicalPositiveRadius => f r) 2 physicalRadiusMeasure) :
    IntegrableOn (fun r : ℝ => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  change Integrable (fun r : PhysicalPositiveRadius => ‖f r‖ ^ 2)
    ((volume.comap Subtype.val).withDensity
      (fun r : PhysicalPositiveRadius => ENNReal.ofReal (r.1 ^ (11 : ℕ)))) at hi
  have hw := (integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun r : PhysicalPositiveRadius => ENNReal.ofReal (r.1 ^ (11 : ℕ))) by
      fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hi
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  funext r
  simp only [Function.comp_def, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) 11),
    smul_eq_mul]

theorem homogeneousRadialAngularDerivative_memLp (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a N) :
    MemLp (homogeneousRadialAngularDerivative a N ha ha1 hk h u)
      2 physicalRadiusMeasure := by
  classical
  apply memLp_finsetSum
  intro j _
  exact homogeneousPolarDerivative_angular_memLp a N ha ha1 hk j _
    (memLp_radialTensor_test N j h hh) u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact radial Jacobian and Schwartz radial tests in dimension twelve -/

open MeasureTheory Set LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

/-- The polar radial measure is precisely r¹¹ dr, with no normalization factor. -/
theorem integral_physicalRadiusMeasure (F : ℝ → ℂ) :
    (∫ r : PhysicalPositiveRadius, F r ∂physicalRadiusMeasure) =
      ∫ r in Ioi (0 : ℝ), (r ^ (11 : ℕ) : ℝ) • F r := by
  change (∫ r : PhysicalPositiveRadius, F r ∂(volume.comap Subtype.val).withDensity
    (fun r : PhysicalPositiveRadius => ENNReal.ofReal (r.1 ^ (11 : ℕ)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun r : PhysicalPositiveRadius => ENNReal.ofReal (r.1 ^ (11 : ℕ))) by
      fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  trans ∫ r : PhysicalPositiveRadius, (r.1 ^ (11 : ℕ)) • F r ∂volume.comap Subtype.val
  · apply integral_congr_ae
    filter_upwards [] with r
    rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) 11)]
  · exact integral_subtype_comap (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
      (fun r : ℝ => (r ^ (11 : ℕ)) • F r)

/-- A test supported on the positive half-line has the same full-line integral. -/
theorem integral_Ioi_eq_of_zero_nonpositive (F : ℝ → ℂ)
    (hF : ∀ r, r ≤ 0 → F r = 0) :
    (∫ r in Ioi (0 : ℝ), F r) = ∫ r, F r := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext r
  by_cases hr : 0 < r
  · simp [hr]
  · simp [hr, hF r (le_of_not_gt hr)]

theorem tsupport_radialWeightedSchwartzTest_subset (ψ : 𝓢(ℝ, ℂ)) :
    tsupport (radialWeightedSchwartzTest ψ) ⊆ tsupport ψ := by
  apply closure_mono
  intro r hr
  contrapose! hr
  simp only [Function.mem_support, ne_eq] at hr ⊢
  simp [hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialLaplacianGreen
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The one-dimensional radial Green identity in dimension twelve -/

open Set MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

private theorem compactScalarTest_integrable (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (g : ℝ → ℂ) (hg : Continuous g) :
    Integrable (fun r => φ r * g r) :=
  (φ.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right

theorem compactScalarTest_first_green (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (g g' : ℝ → ℂ)
    (hg : ∀ r, HasDerivAt g (g' r) r) (hg' : Continuous g') :
    (∫ r, φ r * g' r) = -(∫ r, deriv φ r * g r) := by
  let φ' := SchwartzMap.derivCLM ℂ ℂ φ
  have hc' : HasCompactSupport φ' := hc.of_isClosed_subset isClosed_closure
    (SchwartzMap.tsupport_derivCLM_subset ℂ φ)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt
  exact integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.mul ℝ ℂ)
    (fun r _ => φ.hasDerivAt r) (fun r _ => hg r)
    (compactScalarTest_integrable φ hc g' hg')
    (compactScalarTest_integrable φ' hc' g hgc)
    (compactScalarTest_integrable φ hc g hgc)

private theorem deriv_radialWeighted_firstTest (φ : 𝓢(ℝ, ℂ)) (r : ℝ) :
    deriv (radialWeightedSchwartzTest (SchwartzMap.derivCLM ℂ ℂ φ)) r =
      11 * (r : ℂ) ^ 10 * deriv φ r + (r : ℂ) ^ 11 * deriv (deriv φ) r := by
  have hp : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 11) (11 * (r : ℂ) ^ 10) r := by
    convert! ((hasDerivAt_id r).ofReal_comp.pow 11) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hφ : HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
    ((φ.smooth 2).differentiable_deriv_two r).hasDerivAt
  have he : (radialWeightedSchwartzTest (SchwartzMap.derivCLM ℂ ℂ φ) : ℝ → ℂ) =
      fun s : ℝ => (s : ℂ) ^ 11 * deriv φ s := by
    funext s
    rw [radialWeightedSchwartzTest_apply, SchwartzMap.derivCLM_apply]
  rw [he]
  exact (hp.mul hφ).deriv

/-- The radial divergence operator is symmetric against a compact smooth
test. The function being tested only needs two continuous derivatives. -/
theorem radial_divergence_green (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    (A : ℝ → ℂ) (hA : ContDiff ℝ 2 A) :
    (∫ r : ℝ, ((r : ℂ) ^ 11 * deriv (deriv φ) r +
      11 * (r : ℂ) ^ 10 * deriv φ r) * A r) =
    ∫ r : ℝ, φ r * ((r : ℂ) ^ 11 * deriv (deriv A) r +
      11 * (r : ℂ) ^ 10 * deriv A r) := by
  let φ' := SchwartzMap.derivCLM ℂ ℂ φ
  let W := radialWeightedSchwartzTest φ'
  let g : ℝ → ℂ := fun r => (r : ℂ) ^ 11 * deriv A r
  let gd : ℝ → ℂ := fun r => 11 * (r : ℂ) ^ 10 * deriv A r +
    (r : ℂ) ^ 11 * deriv (deriv A) r
  have hAd : ContDiff ℝ 1 (deriv A) := hA.deriv'
  have hAc := hA.continuous_deriv (by norm_num)
  have hAddc := hAd.continuous_deriv (by norm_num)
  have hWc : HasCompactSupport W := hc.of_isClosed_subset isClosed_closure
    ((tsupport_radialWeightedSchwartzTest_subset φ').trans
      (SchwartzMap.tsupport_derivCLM_subset ℂ φ))
  have hg (r : ℝ) : HasDerivAt g (gd r) r := by
    have hp : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 11) (11 * (r : ℂ) ^ 10) r := by
      convert! ((hasDerivAt_id r).ofReal_comp.pow 11) using 1
      all_goals try with_reducible_and_instances rfl
      simp
    exact hp.mul (hAd.differentiable one_ne_zero r).hasDerivAt
  have hgdc : Continuous gd := by
    exact ((continuous_const.mul (Complex.continuous_ofReal.pow 10)).mul hAc).add
      ((Complex.continuous_ofReal.pow 11).mul hAddc)
  have hfirst := compactScalarTest_first_green W hWc A (deriv A)
    (fun r => (hA.differentiable (by norm_num) r).hasDerivAt) hAc
  have hsecond := compactScalarTest_first_green φ hc g gd hg hgdc
  calc
    _ = ∫ r : ℝ, deriv W r * A r := by
      apply integral_congr_ae
      filter_upwards [] with r
      rw [deriv_radialWeighted_firstTest]
      ring
    _ = -(∫ r : ℝ, W r * deriv A r) := by
      simpa only [neg_neg] using congrArg Neg.neg hfirst.symm
    _ = -(∫ r : ℝ, deriv φ r * g r) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with r
      simp only [W, φ', radialWeightedSchwartzTest_apply, SchwartzMap.derivCLM_apply, g]
      ring
    _ = ∫ r : ℝ, φ r * gd r := hsecond.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with r
      dsimp only [gd]
      ring

theorem radial_laplacian_green (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    (A : ℝ → ℂ) (hA : ContDiff ℝ 2 A) (lam : ℂ) :
    (∫ r : ℝ, ((r : ℂ) ^ 11 * deriv (deriv φ) r +
      11 * (r : ℂ) ^ 10 * deriv φ r - lam * (r : ℂ) ^ 9 * φ r) * A r) =
    ∫ r : ℝ, φ r * ((r : ℂ) ^ 11 * deriv (deriv A) r +
      11 * (r : ℂ) ^ 10 * deriv A r - lam * (r : ℂ) ^ 9 * A r) := by
  let φ' := SchwartzMap.derivCLM ℂ ℂ φ
  let φ'' := SchwartzMap.derivCLM ℂ ℂ φ'
  have hc' : HasCompactSupport φ' := hc.of_isClosed_subset isClosed_closure
    (SchwartzMap.tsupport_derivCLM_subset ℂ φ)
  have hc'' : HasCompactSupport φ'' := hc'.of_isClosed_subset isClosed_closure
    (SchwartzMap.tsupport_derivCLM_subset ℂ φ')
  have hiL : Integrable (fun r : ℝ =>
      ((r : ℂ) ^ 11 * deriv (deriv φ) r + 11 * (r : ℂ) ^ 10 * deriv φ r) * A r) := by
    convert (compactScalarTest_integrable φ'' hc''
      (fun r => (r : ℂ) ^ 11 * A r)
      ((Complex.continuous_ofReal.pow 11).mul hA.continuous)).add
      (compactScalarTest_integrable φ' hc' (fun r => 11 * (r : ℂ) ^ 10 * A r)
        ((continuous_const.mul (Complex.continuous_ofReal.pow 10)).mul hA.continuous)) using 1
    all_goals try with_reducible_and_instances rfl
    ext r
    simp only [Pi.add_apply, φ'', φ', SchwartzMap.derivCLM_apply]
    change _ = deriv (deriv φ) r * ((r : ℂ) ^ 11 * A r) +
      deriv φ r * (11 * (r : ℂ) ^ 10 * A r)
    ring
  have hiR := compactScalarTest_integrable φ hc
    (fun r : ℝ => (r : ℂ) ^ 11 * deriv (deriv A) r +
      11 * (r : ℂ) ^ 10 * deriv A r)
    (((Complex.continuous_ofReal.pow 11).mul
      ((hA.deriv' : ContDiff ℝ 1 (deriv A)).continuous_deriv (by norm_num))).add
      ((continuous_const.mul (Complex.continuous_ofReal.pow 10)).mul
        (hA.continuous_deriv (by norm_num))))
  have hiH := compactScalarTest_integrable φ hc
    (fun r : ℝ => lam * (r : ℂ) ^ 9 * A r)
    ((continuous_const.mul (Complex.continuous_ofReal.pow 9)).mul hA.continuous)
  calc
    _ = (∫ r : ℝ, ((r : ℂ) ^ 11 * deriv (deriv φ) r +
        11 * (r : ℂ) ^ 10 * deriv φ r) * A r) -
        ∫ r : ℝ, φ r * (lam * (r : ℂ) ^ 9 * A r) := by
      rw [← integral_sub hiL hiH]
      apply integral_congr_ae
      filter_upwards [] with r
      ring
    _ = (∫ r : ℝ, φ r * ((r : ℂ) ^ 11 * deriv (deriv A) r +
        11 * (r : ℂ) ^ 10 * deriv A r)) -
        ∫ r : ℝ, φ r * (lam * (r : ℂ) ^ 9 * A r) := by
      rw [radial_divergence_green φ hc A hA]
    _ = _ := by
      rw [← integral_sub hiR hiH]
      apply integral_congr_ae
      filter_upwards [] with r
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicRadialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.positiveRadiusExtension_coe _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The classical radial equation for an angular projection

The angular eigenfunction and its degree-zero extension are explicit data.
The radial differential equation follows from Cartesian Green's identity;
no completeness or spectral decomposition assumption is used.
-/

open Set Filter MeasureTheory
open scoped ContDiff SchwartzMap Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem harmonicAngularCoefficient_continuous (Y F : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) (hF : Continuous F) :
    Continuous (harmonicAngularCoefficient Y F) := by
  have h : Continuous (fun p : ℝ × PhysicalUnitSphere => Y p.2.1 * F (p.1 • p.2.1)) :=
    (hY.comp continuous_snd).mul
      (hF.comp (continuous_fst.smul continuous_snd.subtype_val))
  change Continuous (fun r : ℝ => ∫ z : PhysicalUnitSphere,
    Y z.1 * F (r • z.1) ∂physicalSphereMeasure)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := physicalSphereMeasure)
      (f := fun (r : ℝ) (z : PhysicalUnitSphere) => Y z.1 * F (r • z.1)) h isCompact_univ)

private theorem test_and_derivatives_zero_nonpositive (φ : 𝓢(ℝ, ℂ))
    (hs : tsupport φ ⊆ Ioi (0 : ℝ)) (r : ℝ) (hr : r ≤ 0) :
    φ r = 0 ∧ deriv φ r = 0 ∧ deriv (deriv φ) r = 0 := by
  let φ' := SchwartzMap.derivCLM ℂ ℂ φ
  let φ'' := SchwartzMap.derivCLM ℂ ℂ φ'
  have hz : r ∉ tsupport φ := fun h => (not_lt_of_ge hr) (hs h)
  have hz' : r ∉ tsupport φ' := fun h => hz (SchwartzMap.tsupport_derivCLM_subset ℂ φ h)
  have hz'' : r ∉ tsupport φ'' := fun h => hz' (SchwartzMap.tsupport_derivCLM_subset ℂ φ' h)
  exact ⟨image_eq_zero_of_notMem_tsupport hz,
    image_eq_zero_of_notMem_tsupport hz', image_eq_zero_of_notMem_tsupport hz''⟩

theorem harmonicAngularCoefficient_weighted_laplacian
    (Y F : E → ℂ) (lam : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(lam / (‖x‖ ^ 2 : ℝ)) * Y x)
    (hF : ContDiff ℝ 2 F)
    (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    (∫ r : ℝ, φ r * ((r : ℂ) ^ 11 * harmonicAngularCoefficient Y (Δ F) r)) =
    ∫ r : ℝ, ((r : ℂ) ^ 11 * deriv (deriv φ) r +
      11 * (r : ℂ) ^ 10 * deriv φ r - lam * (r : ℂ) ^ 9 * φ r) *
        harmonicAngularCoefficient Y F r := by
  have hw := harmonicAngularCoefficient_annular_laplacian Y F lam hY hRay hEigen hF φ hc hs
  have hleft : (∫ r : PhysicalPositiveRadius, φ r * harmonicAngularCoefficient Y (Δ F) r
      ∂physicalRadiusMeasure) =
      ∫ r : ℝ, φ r * ((r : ℂ) ^ 11 * harmonicAngularCoefficient Y (Δ F) r) := by
    rw [integral_physicalRadiusMeasure
      (fun r : ℝ => φ r * harmonicAngularCoefficient Y (Δ F) r)]
    calc
      _ = ∫ r in Ioi (0 : ℝ), φ r * ((r : ℂ) ^ 11 *
          harmonicAngularCoefficient Y (Δ F) r) := by
        apply integral_congr_ae
        filter_upwards [] with r
        simp only [Complex.real_smul, Complex.ofReal_pow]
        ring
      _ = _ := integral_Ioi_eq_of_zero_nonpositive _ (fun r hr => by
        rw [(test_and_derivatives_zero_nonpositive φ hs r hr).1, zero_mul])
  have hright : (∫ r : PhysicalPositiveRadius,
      (deriv (deriv φ) r + ((11 / r.1 : ℝ) : ℂ) * deriv φ r -
        lam / (r.1 ^ 2 : ℝ) * φ r) * harmonicAngularCoefficient Y F r
        ∂physicalRadiusMeasure) =
      ∫ r : ℝ, ((r : ℂ) ^ 11 * deriv (deriv φ) r +
        11 * (r : ℂ) ^ 10 * deriv φ r - lam * (r : ℂ) ^ 9 * φ r) *
          harmonicAngularCoefficient Y F r := by
    rw [integral_physicalRadiusMeasure (fun r : ℝ =>
      (deriv (deriv φ) r + ((11 / r : ℝ) : ℂ) * deriv φ r -
        lam / (r ^ 2 : ℝ) * φ r) * harmonicAngularCoefficient Y F r)]
    calc
      _ = ∫ r in Ioi (0 : ℝ), ((r : ℂ) ^ 11 * deriv (deriv φ) r +
          11 * (r : ℂ) ^ 10 * deriv φ r - lam * (r : ℂ) ^ 9 * φ r) *
            harmonicAngularCoefficient Y F r := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp [hrC]
      _ = _ := integral_Ioi_eq_of_zero_nonpositive _ (fun r hr => by
        obtain ⟨h0, h1, h2⟩ := test_and_derivatives_zero_nonpositive φ hs r hr
        simp only [h0, h1, h2, mul_zero, add_zero, sub_zero, zero_mul])
  exact hleft.symm.trans (hw.trans hright)

private theorem compact_positive_test_integrable (G : ℝ → ℂ)
    (hG : ContinuousOn G (Ioi (0 : ℝ))) (φ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0 : ℝ)) :
    Integrable (fun r => φ r * G r) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left _ _).trans (subset_tsupport φ))).mp
  exact IntegrableOn.continuousOn_mul φ.continuous.continuousOn
    (hG.locallyIntegrableOn measurableSet_Ioi |>.integrableOn_compact_subset hs hc) hc

theorem radial_laplacian_eq_of_weighted_tests (A B : ℝ → ℂ) (lam : ℂ)
    (hA : ContDiff ℝ 2 A) (hB : ContinuousOn B (Ioi (0 : ℝ)))
    (htest : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ioi (0 : ℝ) →
      (∫ r : ℝ, φ r * ((r : ℂ) ^ 11 * B r)) =
      ∫ r : ℝ, ((r : ℂ) ^ 11 * deriv (deriv φ) r +
        11 * (r : ℂ) ^ 10 * deriv φ r - lam * (r : ℂ) ^ 9 * φ r) * A r) :
    ∀ r : ℝ, 0 < r → B r = deriv (deriv A) r +
      ((11 / r : ℝ) : ℂ) * deriv A r - lam / (r ^ 2 : ℝ) * A r := by
  let L : ℝ → ℂ := fun r => (r : ℂ) ^ 11 * deriv (deriv A) r +
    11 * (r : ℂ) ^ 10 * deriv A r - lam * (r : ℂ) ^ 9 * A r
  let G : ℝ → ℂ := fun r => (r : ℂ) ^ 11 * B r
  let R : ℝ → ℂ := fun r => G r - L r
  have hLc : Continuous L :=
    (((Complex.continuous_ofReal.pow 11).mul
      ((hA.deriv' : ContDiff ℝ 1 (deriv A)).continuous_deriv (by norm_num))).add
      ((continuous_const.mul (Complex.continuous_ofReal.pow 10)).mul
        (hA.continuous_deriv (by norm_num)))).sub
      ((continuous_const.mul (Complex.continuous_ofReal.pow 9)).mul hA.continuous)
  have hGc : ContinuousOn G (Ioi (0 : ℝ)) :=
    (Complex.continuous_ofReal.pow 11).continuousOn.mul hB
  have hRc : ContinuousOn R (Ioi (0 : ℝ)) := hGc.sub hLc.continuousOn
  have heq := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hRc.locallyIntegrableOn measurableSet_Ioi) (by
      intro φ hφ hc hs
      have hcc : HasCompactSupport (fun r => (φ r : ℂ)) :=
        hc.comp_left (g := Complex.ofReal) (by simp)
      let ψ : 𝓢(ℝ, ℂ) := hcc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
      have hψc : HasCompactSupport ψ := hcc
      have hψs : tsupport ψ ⊆ Ioi (0 : ℝ) := by
        change closure (Function.support (fun r => (φ r : ℂ))) ⊆ Ioi (0 : ℝ)
        have he : Function.support (fun r => (φ r : ℂ)) = Function.support φ := by
          ext r
          simp
        rwa [he]
      have hiG := compact_positive_test_integrable G hGc ψ hψc hψs
      have hiL := compact_positive_test_integrable L hLc.continuousOn ψ hψc hψs
      have hh : (∫ r : ℝ, ψ r * G r) = ∫ r : ℝ, ψ r * L r :=
        (htest ψ hψc hψs).trans (radial_laplacian_green ψ hψc A hA lam)
      calc
        (∫ r : ℝ, φ r • R r) = ∫ r : ℝ, ψ r * G r - ψ r * L r := by
          apply integral_congr_ae
          filter_upwards [] with r
          change φ r • (G r - L r) = (φ r : ℂ) * G r - (φ r : ℂ) * L r
          rw [Complex.real_smul, mul_sub]
        _ = (∫ r : ℝ, ψ r * G r) - ∫ r : ℝ, ψ r * L r := integral_sub hiG hiL
        _ = 0 := sub_eq_zero.mpr hh)
  have hz : EqOn R (fun _ => (0 : ℂ)) (Ioi (0 : ℝ)) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr heq)
      isOpen_Ioi hRc continuousOn_const
  intro r hr
  have hL : (r : ℂ) ^ 11 * B r = L r := sub_eq_zero.mp (hz hr)
  apply mul_left_cancel₀ (pow_ne_zero 11 (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [hL]
  dsimp only [L]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]

/-- The actual homogeneous-space physical realization satisfies the
classical radial Laplacian identity in every explicit harmonic channel. -/
theorem homogeneous_harmonic_radial_laplacian
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : HomogeneousY a k) (Y : E → ℂ) (lam : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(lam / (‖x‖ ^ 2 : ℝ)) * Y x)
    (r : ℝ) (hr : 0 < r) :
    harmonicAngularCoefficient Y (Δ (fun x : E => homogeneousPhysicalCLM a k ha ha1 hk u x)) r =
      deriv (deriv (harmonicAngularCoefficient Y (homogeneousPhysicalCLM a k ha ha1 hk u))) r +
      ((11 / r : ℝ) : ℂ) *
        deriv (harmonicAngularCoefficient Y (homogeneousPhysicalCLM a k ha ha1 hk u)) r -
      lam / (r ^ 2 : ℝ) *
        harmonicAngularCoefficient Y (homogeneousPhysicalCLM a k ha ha1 hk u) r := by
  let F : E → ℂ := homogeneousPhysicalCLM a k ha ha1 hk u
  have hF : ContDiff ℝ 2 F := contDiff_homogeneousPhysical a k ha ha1 hk u
  have hYs : Continuous (fun z : PhysicalUnitSphere => Y z.1) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : z.1 ≠ 0 := by
      have hn : ‖z.1‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using z.2
      intro he
      simp [he] at hn
    exact (hY z.1 hz).continuousAt.comp continuous_subtype_val.continuousAt
  let h : PhysicalUnitSphere → ℂ := fun z => star (Y z.1)
  have hh : MemLp h 2 physicalSphereMeasure := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hYs.star.continuousOn
    exact MemLp.of_bound hYs.star.aestronglyMeasurable B
      (Eventually.of_forall fun z => hB z (mem_univ z))
  have hA : ContDiff ℝ 2 (harmonicAngularCoefficient Y F) := by
    have he : homogeneousAngularProjection a k ha ha1 hk h u =
        harmonicAngularCoefficient Y F := by
      funext t
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [h, RCLike.inner_apply', starRingEnd_apply, star_star, F]
    rw [← he]
    exact contDiff_homogeneousAngularProjection a k ha ha1 hk h hh u
  apply radial_laplacian_eq_of_weighted_tests
    (harmonicAngularCoefficient Y F) (harmonicAngularCoefficient Y (Δ F)) lam hA
    (harmonicAngularCoefficient_continuous Y (Δ F) hYs
      (continuous_laplacian_of_contDiff_two F hF)).continuousOn
    (fun φ hc hs => harmonicAngularCoefficient_weighted_laplacian
      Y F lam hY hRay hEigen hF φ hc hs) r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTransport
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem memLp_star_harmonicSphere (Y : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) :
    MemLp (fun z : PhysicalUnitSphere => star (Y z.1)) 2 physicalSphereMeasure := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hY.star.continuousOn
  exact MemLp.of_bound hY.star.aestronglyMeasurable B
    (Eventually.of_forall fun z => hB z (mem_univ z))

theorem homogeneous_harmonic_projection (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (Y : E → ℂ) :
    homogeneousAngularProjection a k ha ha1 hk (fun z => star (Y z.1)) u =
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x) := by
  funext r
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [RCLike.inner_apply', starRingEnd_apply, star_star]

theorem homogeneous_harmonic_contDiff (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (Y : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) :
    ContDiff ℝ 2 (harmonicAngularCoefficient Y
      (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x)) := by
  rw [← homogeneous_harmonic_projection a k ha ha1 hk u Y]
  exact contDiff_homogeneousAngularProjection a k ha ha1 hk _
    (memLp_star_harmonicSphere Y hY) u

theorem homogeneous_harmonic_deriv (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (Y : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) (r : ℝ) :
    deriv (harmonicAngularCoefficient Y
      (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x)) r =
    ∫ z : PhysicalUnitSphere, Y z.1 *
      fderiv ℝ (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x) (r • z.1) z.1
      ∂physicalSphereMeasure := by
  rw [← homogeneous_harmonic_projection a k ha ha1 hk u Y]
  have hd := (hasDerivAt_homogeneousAngularProjection a k ha ha1 hk
    (fun z => star (Y z.1)) (memLp_star_harmonicSphere Y hY) u r).deriv
  simpa only [RCLike.inner_apply', starRingEnd_apply, star_star] using hd

theorem homogeneous_harmonic_euler (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (Y : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) (r : ℝ) :
    harmonicAngularCoefficient Y
      (fun x => fderiv ℝ (fun y => homogeneousPhysicalCLM a k ha ha1 hk u y) x x) r =
    (r : ℂ) * deriv (harmonicAngularCoefficient Y
      (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x)) r := by
  rw [homogeneous_harmonic_deriv a k ha ha1 hk u Y hY r, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [map_smul, Complex.real_smul]
  ring

theorem harmonicAngularCoefficient_four (Y F₁ F₂ F₃ F₄ : E → ℂ)
    (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1))
    (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h₃ : Continuous F₃) (h₄ : Continuous F₄)
    (c₁ c₂ c₃ c₄ : ℂ) (r : ℝ) :
    harmonicAngularCoefficient Y
      (fun x => c₁ * F₁ x + c₂ * F₂ x + c₃ * F₃ x + c₄ * F₄ x) r =
      c₁ * harmonicAngularCoefficient Y F₁ r + c₂ * harmonicAngularCoefficient Y F₂ r +
      c₃ * harmonicAngularCoefficient Y F₃ r + c₄ * harmonicAngularCoefficient Y F₄ r := by
  have hi₁ := (integrable_harmonicSphere_product Y F₁ hY h₁ r).const_mul c₁
  have hi₂ := (integrable_harmonicSphere_product Y F₂ hY h₂ r).const_mul c₂
  have hi₃ := (integrable_harmonicSphere_product Y F₃ hY h₃ r).const_mul c₃
  have hi₄ := (integrable_harmonicSphere_product Y F₄ hY h₄ r).const_mul c₄
  change (∫ z : PhysicalUnitSphere, Y z.1 *
    (c₁ * F₁ (r • z.1) + c₂ * F₂ (r • z.1) + c₃ * F₃ (r • z.1) + c₄ * F₄ (r • z.1))
    ∂physicalSphereMeasure) = _
  calc
    _ = ∫ z : PhysicalUnitSphere,
        c₁ * (Y z.1 * F₁ (r • z.1)) + c₂ * (Y z.1 * F₂ (r • z.1)) +
        c₃ * (Y z.1 * F₃ (r • z.1)) + c₄ * (Y z.1 * F₄ (r • z.1))
        ∂physicalSphereMeasure := by
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    _ = _ := by
      have hsum₄ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
      have hsum₃ := integral_add (hi₁.add hi₂) hi₃
      have hsum₂ := integral_add hi₁ hi₂
      simp only [Pi.add_apply] at hsum₄ hsum₃ hsum₂
      rw [hsum₄, hsum₃, hsum₂]
      simp only [integral_const_mul, harmonicAngularCoefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeTestDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The explicit adjoint free generator on Schwartz tests

The Fourier-test generator has coefficients -a+ib, -i|xi|² and the
negative half Euler derivative. These are computed from the exact
similarity action, with the twelve-dimensional Jacobian already included.
-/

open scoped SchwartzMap

namespace DefocusingNLS

theorem hasDerivAt_homogeneousPhysicalAmplitude (a b t : ℝ) :
    HasDerivAt (homogeneousPhysicalAmplitude a b)
      (homogeneousPhysicalAmplitude a b t * (-(a : ℂ) + Complex.I * (b : ℂ))) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ)
    (-(a : ℂ) + Complex.I * (b : ℂ)) t
  have hf : (fun s : ℝ => NormedSpace.exp (s • (-(a : ℂ) + Complex.I * (b : ℂ)))) =
      homogeneousPhysicalAmplitude a b := by
    funext s
    rw [Complex.real_smul, ← Complex.exp_eq_exp_ℂ, homogeneousPhysicalAmplitude_eq]
    congr 1
    ring
  have he := congrFun hf t
  rw [hf, he] at h
  exact h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalFreeKernel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual free flow as one physical Fourier kernel

This formula isolates all time dependence in a smooth scalar kernel. The
second Fourier moment supplies an integrable bound for its derivative.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFreeOperator_physical_integral (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFreeOperator a b k t ha ha1 hk u) y =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) *
        ∫ ξ : E, homogeneousPhysicalFreeKernel a b t y ξ * u ξ := by
  rw [homogeneousFreeOperator_physical, homogeneousSchrodingerOperator_physical,
    inverseRadianFourier]
  unfold radianFourierIntegral
  have he : (∫ ξ : E,
      Complex.exp (((-⟪ξ, -(Real.exp (-t / 2) • y)⟫ : ℝ) : ℂ) * Complex.I) *
        (homogeneousSchrodingerPhase (1 - Real.exp (-t)) ξ * u ξ)) =
      ∫ ξ : E, Complex.exp
        (((-(1 - Real.exp (-t)) * ‖ξ‖ ^ 2 + Real.exp (-t / 2) * ⟪ξ, y⟫ : ℝ) : ℂ) * Complex.I) * u ξ := by
    apply integral_congr_ae
    filter_upwards [] with ξ
    have hi : -⟪ξ, -(Real.exp (-t / 2) • y)⟫ = Real.exp (-t / 2) * ⟪ξ, y⟫ := by
      simp only [inner_neg_right, inner_smul_right, neg_neg]
    rw [hi, homogeneousSchrodingerPhase]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he]
  unfold homogeneousPhysicalFreeKernel
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalKernelDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiating the exact physical free kernel

The estimates are on the scalar kernel itself. They require only the second
Fourier moment, already proved for every vector in the manuscript's Y space.
-/

open Set
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem physicalPhase_hasDerivAt (t : ℝ) (y ξ : E) :
    HasDerivAt (fun s : ℝ => -(1 - Real.exp (-s)) * ‖ξ‖ ^ 2 +
      Real.exp (-s / 2) * ⟪ξ, y⟫)
      (-Real.exp (-t) * ‖ξ‖ ^ 2 - Real.exp (-t / 2) / 2 * ⟪ξ, y⟫) t := by
  have he := ((hasDerivAt_id t).neg).exp
  have hr := (((hasDerivAt_id t).neg).div_const 2).exp
  have h := ((((hasDerivAt_const t (1 : ℝ)).sub he).neg).mul_const (‖ξ‖ ^ 2)).add
    (hr.mul_const ⟪ξ, y⟫)
  refine (h.congr_deriv ?_ : _)
  show _ = _
  first | (simp; ring) | ring1

theorem hasDerivAt_homogeneousPhysicalFreeKernel (a b t : ℝ) (y ξ : E) :
    HasDerivAt (fun s : ℝ => homogeneousPhysicalFreeKernel a b s y ξ)
      (homogeneousPhysicalFreeKernelDerivative a b t y ξ) t := by
  have hp := (((physicalPhase_hasDerivAt t y ξ).ofReal_comp).mul_const Complex.I).cexp
  have h := (hasDerivAt_homogeneousPhysicalAmplitude a b t).mul hp
  refine h.congr_deriv (Eq.symm ?_)
  · unfold homogeneousPhysicalFreeKernelDerivative homogeneousPhysicalFreeKernel
    ring

theorem homogeneousPhysicalFreeKernelDerivative_norm_le (a b t : ℝ) (y ξ : E) :
    ‖homogeneousPhysicalFreeKernelDerivative a b t y ξ‖ ≤ Real.exp (-a * t) *
      (‖-(a : ℂ) + Complex.I * (b : ℂ)‖ +
        Real.exp (-t) * ‖ξ‖ ^ 2 + Real.exp (-t / 2) / 2 * ‖ξ‖ * ‖y‖) := by
  have hreal : |(-Real.exp (-t) * ‖ξ‖ ^ 2 - Real.exp (-t / 2) / 2 * ⟪ξ, y⟫ : ℝ)| ≤
      Real.exp (-t) * ‖ξ‖ ^ 2 + Real.exp (-t / 2) / 2 * ‖ξ‖ * ‖y‖ := by
    calc
      _ ≤ |-Real.exp (-t) * ‖ξ‖ ^ 2| + |Real.exp (-t / 2) / 2 * ⟪ξ, y⟫| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le (-Real.exp (-t) * ‖ξ‖ ^ 2) (Real.exp (-t / 2) / 2 * ⟪ξ, y⟫)
      _ = Real.exp (-t) * ‖ξ‖ ^ 2 + Real.exp (-t / 2) / 2 * |⟪ξ, y⟫| := by
        rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _),
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-t / 2) / 2)]
      _ ≤ _ := by
        simpa only [mul_assoc] using add_le_add (le_refl (Real.exp (-t) * ‖ξ‖ ^ 2))
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ y)
            (show 0 ≤ Real.exp (-t / 2) / 2 by positivity))
  unfold homogeneousPhysicalFreeKernelDerivative
  rw [norm_mul, homogeneousPhysicalFreeKernel_norm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simpa only [add_assoc] using add_le_add (le_refl ‖-(a : ℂ) + Complex.I * (b : ℂ)‖) hreal

theorem homogeneousPhysicalFreeKernelDerivative_local_bound (a b t : ℝ) (ha : 0 < a)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (y ξ : E) :
    ‖homogeneousPhysicalFreeKernelDerivative a b t y ξ‖ ≤
      (Real.exp a * (‖-(a : ℂ) + Complex.I * (b : ℂ)‖ +
        Real.exp 1 * (1 + ‖y‖))) * (1 + ‖ξ‖ ^ 2) := by
  have hA : Real.exp (-a * t) ≤ Real.exp a := Real.exp_le_exp.mpr (by nlinarith [ht.1])
  have hE : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [ht.1])
  have hR : Real.exp (-t / 2) / 2 ≤ Real.exp 1 := by
    have h := Real.exp_le_exp.mpr (show -t / 2 ≤ (1 : ℝ) by linarith [ht.1])
    linarith [Real.exp_pos (-t / 2)]
  have hξ : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1), norm_nonneg ξ]
  have h₁ : ‖-(a : ℂ) + Complex.I * (b : ℂ)‖ + Real.exp (-t) * ‖ξ‖ ^ 2 +
      Real.exp (-t / 2) / 2 * ‖ξ‖ * ‖y‖ ≤
      (‖-(a : ℂ) + Complex.I * (b : ℂ)‖ + Real.exp 1 * (1 + ‖y‖)) *
        (1 + ‖ξ‖ ^ 2) := by
    calc
      _ ≤ ‖-(a : ℂ) + Complex.I * (b : ℂ)‖ + Real.exp 1 * ‖ξ‖ ^ 2 +
          Real.exp 1 * (1 + ‖ξ‖ ^ 2) * ‖y‖ := by gcongr
      _ ≤ _ := by
        nlinarith [mul_nonneg (norm_nonneg (-(a : ℂ) + Complex.I * (b : ℂ)))
          (sq_nonneg ‖ξ‖), Real.exp_pos (1 : ℝ)]
  exact (homogeneousPhysicalFreeKernelDerivative_norm_le a b t y ξ).trans
    ((mul_le_mul hA h₁ (by positivity) (Real.exp_nonneg _)).trans_eq (by ring))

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

theorem homogeneousComplexification_real (T : H →L[ℝ] H) (z : H × H) :
    X (homogeneousComplexification a k ha ha1 hk T z) = T (X z) := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexification_apply,
    homogeneousConjugation_complex_smul, map_add, homogeneousConjugation_involutive,
    Complex.conj_I]
  match_scalars <;> ring_nf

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

/-- Every strong right derivative of the actual flow identifies the free
generator after subtracting the actual linearized potential. -/
theorem homogeneousFree_derivWithin_of_linearized (u v : HomogeneousY a k)
    (hu : HasDerivWithinAt (fun t : ℝ => S t.toNNReal u) v (Ici 0) 0) :
    HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk u)
      (v - B u) (Ici 0) 0 := by
  have hD := (hasDerivAt_homogeneousDuhamel_zero a b k ha ha1 hk
    (homogeneousLinearizedHistory a b k ha ha1 hk m q u)
    (continuous_homogeneousLinearizedHistory a b k ha ha1 hk m q u)).hasDerivWithinAt
      (s := Ici 0)
  rw [homogeneousLinearizedHistory_zero] at hD
  apply (hu.sub hD).congr
  · intro t ht
    have he := homogeneousLinearizedStep_duhamel a b k ha ha1 hk m q t.toNNReal u
    have he' : S t.toNNReal u = homogeneousFreeOperator a b k t ha ha1 hk u +
        homogeneousDuhamel a b k ha ha1 hk t
          (homogeneousLinearizedHistory a b k ha ha1 hk m q u) := by
      simpa only [Real.coe_toNNReal t ht] using he
    exact (eq_sub_iff_add_eq.mpr he'.symm)
  · simp only [homogeneousFreeOperator_zero, Real.toNNReal_zero,
      homogeneousLinearizedStep_zero, ContinuousLinearMap.id_apply,
      Pi.sub_apply, homogeneousDuhamel, intervalIntegral.integral_same, sub_zero]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGeneratorCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite generator eigenvectors in the actual evolution domain

An eigenvector on the finite contour space evolves by its scalar
exponential. Its two real coordinates therefore belong to the free
generator domain and satisfy the exact bounded-potential equations.
-/

open Set
open scoped NNReal

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem projectionSemigroup_eigenvector (S : ℝ≥0 → E →L[ℂ] E)
    (Q : E →L[ℂ] E) (hcomm : ∀ t, Commute (S t) Q)
    (hfin : FiniteDimensional ℂ Q.range) (G : Q.range →L[ℂ] Q.range)
    (hG : ∀ t, projectionSemigroupRestriction S Q hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (u : Q.range) (hu : G u = lam • u) (t : ℝ≥0) :
    S t (u : E) = Complex.exp (((t : ℝ) : ℂ) * lam) • (u : E) := by
  let : FiniteDimensional ℂ Q.range := hfin
  let : CompleteSpace Q.range := FiniteDimensional.complete ℂ Q.range
  have he := congrArg (fun L : Q.range →L[ℂ] Q.range => (L u : E)) (hG t)
  change S t (u : E) = (NormedSpace.exp ((t : ℝ) • G) u : E) at he
  rw [real_smul_operator_exp_apply_of_eigenvector G lam u hu] at he
  exact he

omit [CompleteSpace E] in
theorem hasDerivWithinAt_semigroup_eigenvector
    (S : ℝ≥0 → E →L[ℂ] E) (lam : ℂ) (u : E)
    (hu : ∀ t : ℝ≥0, S t u = Complex.exp (((t : ℝ) : ℂ) * lam) • u) :
    HasDerivWithinAt (fun t : ℝ => S t.toNNReal u) (lam • u) (Ici 0) 0 := by
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * lam)) lam 0 := by
    simpa only [Complex.real_smul, zero_smul, NormedSpace.exp_zero, one_mul,
      ← Complex.exp_eq_exp_ℂ] using (hasDerivAt_exp_smul_const (𝕂 := ℝ) lam (0 : ℝ))
  apply (he.smul_const u).hasDerivWithinAt.congr
  · intro t ht
    simpa only [Real.coe_toNNReal t ht] using hu t.toNNReal
  · simpa only [Real.toNNReal_zero, NNReal.coe_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_smul] using hu 0

end Abstract

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalGeneratorIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical integral formula for the strong free generator

The derivative comes from the actual Fourier representation of the free
flow. In particular it applies to the generator vectors selected by the
finite spectral contour, with no additional spatial regularity hypothesis.
-/

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem continuous_physicalFreeKernel (a b t : ℝ) (y : E) :
    Continuous (fun ξ : E => homogeneousPhysicalFreeKernel a b t y ξ) := by
  unfold homogeneousPhysicalFreeKernel
  fun_prop

private theorem continuous_physicalFreeKernelDerivative (a b t : ℝ) (y : E) :
    Continuous (fun ξ : E => homogeneousPhysicalFreeKernelDerivative a b t y ξ) := by
  have hK := continuous_physicalFreeKernel a b t y
  unfold homogeneousPhysicalFreeKernelDerivative
  apply hK.mul
  fun_prop

theorem hasDerivAt_homogeneousFree_physical (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (y : E) :
    HasDerivAt (fun t : ℝ => homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousFreeOperator a b k t ha ha1 hk u) y)
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, homogeneousPhysicalFreeKernelDerivative a b 0 y ξ * u ξ) 0 := by
  have hu := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1
  have h₂ := integrable_homogeneousFourier_secondMoment a k ha ha1 hk u
  let C := Real.exp a * (‖-(a : ℂ) + Complex.I * (b : ℂ)‖ + Real.exp 1 * (1 + ‖y‖))
  have hbound : Integrable (fun ξ : E => C * (1 + ‖ξ‖ ^ 2) * ‖u ξ‖) := by
    convert (hu.norm.add h₂).const_mul C using 1
    all_goals try with_reducible_and_instances rfl
    funext ξ
    dsimp only [Pi.add_apply]
    ring
  have hzero : Integrable (fun ξ : E => homogeneousPhysicalFreeKernel a b 0 y ξ * u ξ) := by
    apply hu.norm.mono' ((continuous_physicalFreeKernel a b 0 y).aestronglyMeasurable.mul
      hu.aestronglyMeasurable)
    filter_upwards [] with ξ
    dsimp only [Pi.mul_apply]
    rw [norm_mul, homogeneousPhysicalFreeKernel_norm]
    simp
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := (0 : ℝ)) (s := Ioo (-1 : ℝ) 1)
    (F := fun t ξ => homogeneousPhysicalFreeKernel a b t y ξ * u ξ)
    (F' := fun t ξ => homogeneousPhysicalFreeKernelDerivative a b t y ξ * u ξ)
    (bound := fun ξ => C * (1 + ‖ξ‖ ^ 2) * ‖u ξ‖)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (continuous_physicalFreeKernel a b t y).aestronglyMeasurable.mul
      hu.aestronglyMeasurable)
    hzero
    ((continuous_physicalFreeKernelDerivative a b 0 y).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (by
      filter_upwards [] with ξ t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (homogeneousPhysicalFreeKernelDerivative_local_bound a b t ha ht y ξ) (norm_nonneg _))
    hbound
    (by
      filter_upwards [] with ξ t _
      exact (hasDerivAt_homogeneousPhysicalFreeKernel a b t y ξ).mul_const (u ξ))
  have he : (fun t : ℝ => homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousFreeOperator a b k t ha ha1 hk u) y) =
      (fun t : ℝ => (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, homogeneousPhysicalFreeKernel a b t y ξ * u ξ) := by
    funext t
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using homogeneousFreeOperator_physical_integral a b k t ha ha1 hk u y
  rw [he]
  exact hd.2.const_mul _

theorem homogeneousFree_generator_physical_integral (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u v : HomogeneousY a k)
    (hu : HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk u)
      v (Ici 0) 0) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk v y =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, homogeneousPhysicalFreeKernelDerivative a b 0 y ξ * u ξ := by
  let L := (homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ
  have hL (f : HomogeneousY a k) : L f = homogeneousPhysicalCLM a k ha ha1 hk f y := rfl
  have h₁ := L.hasFDerivAt.comp_hasDerivWithinAt 0 hu
  have h₂ := (hasDerivAt_homogeneousFree_physical a b k ha ha1 hk u y).hasDerivWithinAt
    (s := Ici 0)
  have he := (h₁.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h₂.derivWithin (uniqueDiffWithinAt_Ici 0))
  simpa only [hL, Function.comp_def] using he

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
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

theorem fderiv_homogeneousPhysical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (x v : E) :
    fderiv ℝ (fun z : E => homogeneousPhysicalCLM a k ha ha1 hk u z) x v =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
          (Complex.I * (⟪ξ, v⟫ : ℂ)) * u ξ := by
  simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one, pow_one] using
    iteratedFDeriv_homogeneousPhysical a k ha ha1 hk u 1 (by norm_num) x (fun _ => v)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousClassicalGenerator
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual strong free generator is the classical differential operator -/

open Set MeasureTheory
open scoped RealInnerProductSpace Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem physicalPhase_norm (x ξ : E) : ‖physicalPhase x ξ‖ = 1 := by
  simp [physicalPhase, Complex.norm_exp]

private theorem physicalPhase_continuous (x : E) : Continuous (physicalPhase x) := by
  unfold physicalPhase
  fun_prop

private theorem physicalGenerator_integrable (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (x : E) :
    Integrable (fun ξ : E => physicalPhase x ξ * u ξ) ∧
      Integrable (fun ξ : E => physicalPhase x ξ * (Complex.I * (⟪ξ, x⟫ : ℂ)) * u ξ) ∧
      Integrable (fun ξ : E => physicalPhase x ξ * (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ) := by
  have hu := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1
  have h₀ : Integrable (fun ξ : E => physicalPhase x ξ * u ξ) := by
    apply hu.norm.mono' ((physicalPhase_continuous x).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    filter_upwards [] with ξ
    simp only [Pi.mul_apply, norm_mul, physicalPhase_norm, one_mul]
    exact le_rfl
  have h₁ : Integrable (fun ξ : E => physicalPhase x ξ * (Complex.I * (⟪ξ, x⟫ : ℂ)) * u ξ) := by
    have hm : AEStronglyMeasurable
        (fun ξ : E => physicalPhase x ξ * (Complex.I * (⟪ξ, x⟫ : ℂ)) * u ξ) volume := by
      apply AEStronglyMeasurable.mul _ hu.aestronglyMeasurable
      apply Continuous.aestronglyMeasurable
      unfold physicalPhase
      fun_prop
    apply ((integrable_homogeneousFourier_moment_le_two a k ha ha1 hk u 1 (by norm_num)).const_mul ‖x‖).mono' hm
    filter_upwards [] with ξ
    simp only [norm_mul, physicalPhase_norm, Complex.norm_I, Complex.norm_real, one_mul, pow_one]
    calc
      |⟪ξ, x⟫| * ‖u ξ‖ ≤ (‖ξ‖ * ‖x‖) * ‖u ξ‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ x) (norm_nonneg _)
      _ = _ := by ring
  have h₂ : Integrable (fun ξ : E => physicalPhase x ξ * (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ) := by
    have hm : AEStronglyMeasurable
        (fun ξ : E => physicalPhase x ξ * (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ) volume := by
      apply AEStronglyMeasurable.mul _ hu.aestronglyMeasurable
      apply Continuous.aestronglyMeasurable
      unfold physicalPhase
      fun_prop
    apply (integrable_homogeneousFourier_secondMoment a k ha ha1 hk u).mono' hm
    filter_upwards [] with ξ
    simpa only [norm_mul, physicalPhase_norm, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ξ‖), one_mul] using
      (le_refl (‖ξ‖ ^ 2 * ‖u ξ‖))
  exact ⟨h₀, h₁, h₂⟩

theorem homogeneousFree_generator_classical (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u v : HomogeneousY a k)
    (hu : HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk u)
      v (Ici 0) 0) (x : E) :
    homogeneousPhysicalCLM a k ha ha1 hk v x =
      Complex.I * Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x -
        (1 / 2 : ℂ) * fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x x +
        (-(a : ℂ) + Complex.I * (b : ℂ)) * homogeneousPhysicalCLM a k ha ha1 hk u x := by
  let P := physicalPhase x
  let F₀ : E → ℂ := fun ξ => P ξ * u ξ
  let F₁ : E → ℂ := fun ξ => P ξ * (Complex.I * (⟪ξ, x⟫ : ℂ)) * u ξ
  let F₂ : E → ℂ := fun ξ => P ξ * (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ
  let c : ℂ := -(a : ℂ) + Complex.I * (b : ℂ)
  let N : ℂ := (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ)
  obtain ⟨h₀, h₁, h₂⟩ := physicalGenerator_integrable a k ha ha1 hk u x
  change Integrable F₀ at h₀
  change Integrable F₁ at h₁
  change Integrable F₂ at h₂
  have hval : homogeneousPhysicalCLM a k ha ha1 hk u x = N * ∫ ξ, F₀ ξ := by
    change inverseRadianFourier (u : E → ℂ) x = _
    simp only [inverseRadianFourier, radianFourierIntegral, inner_neg_right, neg_neg]
    rfl
  have hgrad : fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x x =
      N * ∫ ξ, F₁ ξ := by
    simpa only [N, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat, F₁, P, physicalPhase] using
      fderiv_homogeneousPhysical a k ha ha1 hk u x x
  have hlap : Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x =
      N * ∫ ξ, F₂ ξ := by
    simpa only [N, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat, F₂, P, physicalPhase] using
      laplacian_homogeneousPhysical a k ha ha1 hk u x
  have hD : (fun ξ : E => homogeneousPhysicalFreeKernelDerivative a b 0 x ξ * u ξ) =
      (fun ξ : E => c * F₀ ξ + Complex.I * F₂ ξ - (1 / 2 : ℂ) * F₁ ξ) := by
    funext ξ
    simp only [homogeneousPhysicalFreeKernelDerivative, homogeneousPhysicalFreeKernel,
      homogeneousPhysicalAmplitude_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      neg_zero, zero_div, Real.exp_zero, sub_self, zero_mul, zero_add, one_mul, one_div,
      F₀, F₁, F₂, P, physicalPhase, c]
    push_cast
    ring
  have hadd : (∫ ξ, c * F₀ ξ + Complex.I * F₂ ξ) =
      (∫ ξ, c * F₀ ξ) + ∫ ξ, Complex.I * F₂ ξ := by
    simpa only [Pi.add_apply] using integral_add (h₀.const_mul c) (h₂.const_mul Complex.I)
  have hsub : (∫ ξ, c * F₀ ξ + Complex.I * F₂ ξ - (1 / 2 : ℂ) * F₁ ξ) =
      (∫ ξ, c * F₀ ξ + Complex.I * F₂ ξ) - ∫ ξ, (1 / 2 : ℂ) * F₁ ξ := by
    simpa only [Pi.add_apply] using
      integral_sub ((h₀.const_mul c).add (h₂.const_mul Complex.I)) (h₁.const_mul (1 / 2 : ℂ))
  rw [homogeneousFree_generator_physical_integral a b k ha ha1 hk u v hu x, hD,
    hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul, hval, hgrad, hlap]
  dsimp only [N, c]
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousClassicalLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Classical equations for actual linearized generator vectors

The potential here is the proved derivative of the odd-power nonlinearity
on the faithful Y space. Neither a spatial smoothness assumption nor an
independent differential-operator eigenvalue hypothesis is introduced.
-/

open Set
open scoped Laplacian ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLinearized_domain_classical (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q u v : HomogeneousY a k)
    (hu : HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk u)
      (v - homogeneousLinearizedPotential a k ha ha1 hk m q u) (Ici 0) 0) (x : E) :
    homogeneousPhysicalCLM a k ha ha1 hk v x =
      Complex.I * Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x -
        (1 / 2 : ℂ) * fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x x +
        (-(a : ℂ) + Complex.I * (b : ℂ)) * homogeneousPhysicalCLM a k ha ha1 hk u x -
        Complex.I * oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q x)
          (homogeneousPhysicalCLM a k ha ha1 hk u x) := by
  have h := homogeneousFree_generator_classical a b k ha ha1 hk u
    (v - homogeneousLinearizedPotential a k ha ha1 hk m q u) hu x
  rw [map_sub, ZeroAtInftyContinuousMap.sub_apply, homogeneousLinearizedPotential_physical] at h
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousContourDomain
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Every finite contour vector lies in the actual generator domain

The bounded matrix generator differentiates the restricted semigroup. Its
inclusion in Y × Y differentiates the original evolution, including vectors
in nontrivial Jordan chains.
-/

open Set
open scoped NNReal

namespace DefocusingNLS

/-- Both real coordinates of an arbitrary complexified generator vector
satisfy the exact bounded-potential perturbation identity. -/
theorem homogeneous_generator_free_coordinates (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (w z : HomogeneousY a k × HomogeneousY a k)
    (hw : HasDerivWithinAt (fun t : ℝ =>
      homogeneousComplexLinearizedStep a b k ha ha1 hk m q t.toNNReal w) z (Ici 0) 0) :
    let X := homogeneousComplexReal a k ha ha1 hk
    let Y := homogeneousComplexImag a k ha ha1 hk
    let B := homogeneousLinearizedPotential a k ha ha1 hk m q
    HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk (X w))
      (X z - B (X w)) (Ici 0) 0 ∧
    HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk (Y w))
      (Y z - B (Y w)) (Ici 0) 0 := by
  dsimp only
  have hX := (homogeneousComplexReal a k ha ha1 hk).hasFDerivAt.comp_hasDerivWithinAt 0 hw
  have hY := (homogeneousComplexImag a k ha ha1 hk).hasFDerivAt.comp_hasDerivWithinAt 0 hw
  have hx : HasDerivWithinAt (fun t : ℝ =>
      homogeneousLinearizedStep a b k ha ha1 hk m q t.toNNReal
        (homogeneousComplexReal a k ha ha1 hk w))
      (homogeneousComplexReal a k ha ha1 hk z) (Ici 0) 0 := by
    simpa only [Function.comp_def, homogeneousComplexLinearizedStep,
      homogeneousComplexification_real] using hX
  have hy : HasDerivWithinAt (fun t : ℝ =>
      homogeneousLinearizedStep a b k ha ha1 hk m q t.toNNReal
        (homogeneousComplexImag a k ha ha1 hk w))
      (homogeneousComplexImag a k ha ha1 hk z) (Ici 0) 0 := by
    simpa only [Function.comp_def, homogeneousComplexLinearizedStep,
      homogeneousComplexification_imag] using hY
  exact ⟨homogeneousFree_derivWithin_of_linearized a b k ha ha1 hk m q _ _ hx,
    homogeneousFree_derivWithin_of_linearized a b k ha ha1 hk m q _ _ hy⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousInhomogeneousChannels
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Classical inhomogeneous channels for the actual generator

The same physical differential expression acts on every strong generator
vector. In particular this identifies the forcing in finite-dimensional
Jordan chains, rather than only homogeneous eigenvector equations.
-/

open Set
open scoped Laplacian ZeroAtInfty ComplexConjugate NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem laplacian_channel_add_p1 (u v : E → ℂ) (c : ℂ) (x : E)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun y => u y + c * v y) x = Δ u x + c * Δ v x := by
  have h := hu.laplacian_add (hv.const_smul c)
  calc
    Δ (fun y => u y + c * v y) x = Δ u x + Δ (fun y => c • v y) x := h
    _ = Δ u x + c * Δ v x := by
      congr 1
      exact InnerProductSpace.laplacian_smul c hv

private theorem fderiv_channel_add_p1 (u v : E → ℂ) (c : ℂ) (x : E)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => u y + c * v y) x x =
      fderiv ℝ u x x + c * fderiv ℝ v x x := by
  change (fderiv ℝ (u + c • v) x) x = _
  rw [fderiv_add hu (hv.const_smul c), fderiv_const_smul hv c]
  rfl

private theorem laplacian_channel_star_p1 (u : E → ℂ) (x : E) :
    Δ (fun y => star (u y)) x = star (Δ u x) := by
  exact congrFun (InnerProductSpace.laplacian_CLE_comp_left
    (f := u) (l := (starL' ℝ : ℂ ≃L[ℝ] ℂ))) x

private theorem fderiv_channel_star_p1 (u : E → ℂ) (x : E) :
    fderiv ℝ (fun y => star (u y)) x x = star (fderiv ℝ u x x) := by
  rw [fderiv_star]
  rfl

/-- The strong derivative of the actual complexified flow is precisely the
two-channel physical differential expression. -/
theorem homogeneous_generator_classical_channels (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q : HomogeneousY a k) (w z : HomogeneousY a k × HomogeneousY a k)
    (hw : HasDerivWithinAt (fun t : ℝ =>
      homogeneousComplexLinearizedStep a b k ha ha1 hk m q t.toNNReal w) z (Ici 0) 0) :
    let P := fun f : HomogeneousY a k =>
      fun x : E => homogeneousPhysicalCLM a k ha ha1 hk f x
    ContDiff ℝ 2 (P w.1) ∧ ContDiff ℝ 2 (P w.2) ∧
      ∀ x : E,
      (P z.1 x = Complex.I * Δ (P w.1) x -
        (1 / 2 : ℂ) * fderiv ℝ (P w.1) x x +
        (-(a : ℂ) + Complex.I * (b : ℂ)) * P w.1 x - Complex.I *
          ((((m + 1 : ℕ) : ℂ) * P q x ^ m * star (P q x) ^ m) * P w.1 x +
            ((m : ℂ) * P q x ^ (m + 1) * star (P q x) ^ (m - 1)) * P w.2 x)) ∧
      (P z.2 x = -Complex.I * Δ (P w.2) x -
        (1 / 2 : ℂ) * fderiv ℝ (P w.2) x x +
        (-(a : ℂ) - Complex.I * (b : ℂ)) * P w.2 x + Complex.I *
          (star (((m + 1 : ℕ) : ℂ) * P q x ^ m * star (P q x) ^ m) * P w.2 x +
            star ((m : ℂ) * P q x ^ (m + 1) * star (P q x) ^ (m - 1)) * P w.1 x)) := by
  dsimp only
  let P := fun f : HomogeneousY a k =>
    fun x : E => homogeneousPhysicalCLM a k ha ha1 hk f x
  let X := homogeneousComplexReal a k ha ha1 hk
  let Y := homogeneousComplexImag a k ha ha1 hk
  let u := P (X w)
  let v := P (Y w)
  change ContDiff ℝ 2 (P w.1) ∧ ContDiff ℝ 2 (P w.2) ∧
      ∀ x : E,
      (P z.1 x = Complex.I * Δ (P w.1) x -
        (1 / 2 : ℂ) * fderiv ℝ (P w.1) x x +
        (-(a : ℂ) + Complex.I * (b : ℂ)) * P w.1 x - Complex.I *
          ((((m + 1 : ℕ) : ℂ) * P q x ^ m * star (P q x) ^ m) * P w.1 x +
            ((m : ℂ) * P q x ^ (m + 1) * star (P q x) ^ (m - 1)) * P w.2 x)) ∧
      (P z.2 x = -Complex.I * Δ (P w.2) x -
        (1 / 2 : ℂ) * fderiv ℝ (P w.2) x x +
        (-(a : ℂ) - Complex.I * (b : ℂ)) * P w.2 x + Complex.I *
          (star (((m + 1 : ℕ) : ℂ) * P q x ^ m * star (P q x) ^ m) * P w.2 x +
            star ((m : ℂ) * P q x ^ (m + 1) * star (P q x) ^ (m - 1)) * P w.1 x))
  have hP (f : HomogeneousY a k) : ContDiff ℝ 2 (P f) :=
    contDiff_homogeneousPhysical a k ha ha1 hk f
  refine ⟨hP w.1, hP w.2, ?_⟩
  have hfirst (z : HomogeneousY a k × HomogeneousY a k) :
      P z.1 = fun x => P (X z) x + Complex.I * P (Y z) x := by
    funext x
    have h := congrArg (fun f : HomogeneousY a k => P f x)
      (homogeneousComplexCoordinates_first a k ha ha1 hk z)
    simpa only [P, X, Y, map_add, map_smul, ZeroAtInftyContinuousMap.add_apply,
      ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul] using h.symm
  have hsecond (z : HomogeneousY a k × HomogeneousY a k) :
      P z.2 = fun x => star (P (X z) x) + Complex.I * star (P (Y z) x) := by
    funext x
    have h := congrArg (fun f : HomogeneousY a k => P f x)
      (homogeneousComplexCoordinates_second a k ha ha1 hk z)
    simpa only [P, X, Y, map_add, map_smul, ZeroAtInftyContinuousMap.add_apply,
      ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul,
      homogeneousConjugation_physical, starRingEnd_apply] using h.symm
  have hu := hP (X w)
  have hv := hP (Y w)
  obtain ⟨hX, hY⟩ := homogeneous_generator_free_coordinates a b k ha ha1 hk m q w z hw
  intro x
  have hx := homogeneousLinearized_domain_classical a b k ha ha1 hk m q
    (X w) (X z) hX x
  have hy := homogeneousLinearized_domain_classical a b k ha ha1 hk m q
    (Y w) (Y z) hY x
  change P (X z) x = Complex.I * Δ u x -
    (1 / 2 : ℂ) * fderiv ℝ u x x + (-(a : ℂ) + Complex.I * (b : ℂ)) * u x -
      Complex.I * oddPowerDerivative m (P q x) (u x) at hx
  change P (Y z) x = Complex.I * Δ v x -
    (1 / 2 : ℂ) * fderiv ℝ v x x + (-(a : ℂ) + Complex.I * (b : ℂ)) * v x -
      Complex.I * oddPowerDerivative m (P q x) (v x) at hy
  have hlam₁ : P z.1 x = P (X z) x + Complex.I * P (Y z) x :=
    congrFun (hfirst z) x
  have hlam₂ : P z.2 x = star (P (X z) x) + Complex.I * star (P (Y z) x) :=
    congrFun (hsecond z) x
  have hd₁ := fderiv_channel_add_p1 u v Complex.I x
    (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)
  have hl₁ := laplacian_channel_add_p1 u v Complex.I x hu.contDiffAt hv.contDiffAt
  have hd₂ := fderiv_channel_add_p1 (fun y => star (u y)) (fun y => star (v y)) Complex.I x
    ((hu.differentiable (by norm_num) x).star)
    ((hv.differentiable (by norm_num) x).star)
  have hus : ContDiff ℝ 2 (fun y => star (u y)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hu
  have hvs : ContDiff ℝ 2 (fun y => star (v y)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hv
  have hl₂ := laplacian_channel_add_p1 (fun y => star (u y)) (fun y => star (v y))
    Complex.I x hus.contDiffAt hvs.contDiffAt
  rw [fderiv_channel_star_p1, fderiv_channel_star_p1] at hd₂
  rw [laplacian_channel_star_p1, laplacian_channel_star_p1] at hl₂
  constructor
  · rw [hlam₁, hx, hy, hfirst w, hsecond w]
    rw [hl₁, hd₁]
    simp only [oddPowerDerivative, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul]
    ring
  · rw [hlam₂, hx, hy, hsecond w, hfirst w]
    rw [hl₂, hd₂]
    simp only [oddPowerDerivative, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul,
      star_add, star_sub, star_mul, star_star, star_neg, star_pow]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      map_div₀, map_ofNat, map_one]
    dsimp only [u, v]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicChannels
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual generator vectors satisfy the projected radial system

The source is the actual strong generator derivative. Thus the same result
applies both to eigenvectors and to the inhomogeneous vectors in Jordan chains.
-/

open MeasureTheory Set Filter
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_harmonic_project_equation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u v : HomogeneousY a k)
    (S Y : E → ℂ) (eta cD cE : ℂ) (alpha beta : ℝ → ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(eta / (‖x‖ ^ 2 : ℝ)) * Y x)
    (hS : ∀ x : E, S x =
      cD * Δ (fun y => homogeneousPhysicalCLM a k ha ha1 hk u y) x +
      cE * fderiv ℝ (fun y => homogeneousPhysicalCLM a k ha ha1 hk u y) x x +
      alpha ‖x‖ * homogeneousPhysicalCLM a k ha ha1 hk u x +
      beta ‖x‖ * homogeneousPhysicalCLM a k ha ha1 hk v x)
    (r : ℝ) (hr : 0 < r) :
    let A := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x)
    let B := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk v x)
    harmonicAngularCoefficient Y S r =
      cD * (deriv (deriv A) r + ((11 / r : ℝ) : ℂ) * deriv A r -
        eta / (r ^ 2 : ℝ) * A r) + cE * ((r : ℂ) * deriv A r) +
      alpha r * A r + beta r * B r := by
  let F : E → ℂ := fun x => homogeneousPhysicalCLM a k ha ha1 hk u x
  let G : E → ℂ := fun x => homogeneousPhysicalCLM a k ha ha1 hk v x
  let T : E → ℂ := fun x => fderiv ℝ F x x
  have hF : ContDiff ℝ 2 F := contDiff_homogeneousPhysical a k ha ha1 hk u
  have hG : ContDiff ℝ 2 G := contDiff_homogeneousPhysical a k ha ha1 hk v
  have hT : Continuous T :=
    (contDiff_one_iff_fderiv.mp (hF.of_le (by norm_num))).2.clm_apply continuous_id
  have hYs := continuous_harmonicSphere Y hY
  have he : harmonicAngularCoefficient Y S r =
      harmonicAngularCoefficient Y
        (fun x => cD * Δ F x + cE * T x + alpha r * F x + beta r * G x) r := by
    apply integral_congr_ae
    filter_upwards [] with z
    have hn : ‖r • z.1‖ = r := by
      have hz : ‖z.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one]
    rw [hS, hn]
  rw [harmonicAngularCoefficient_four Y (Δ F) T F G hYs
    (continuous_laplacian_of_contDiff_two F hF) hT hF.continuous hG.continuous
    cD cE (alpha r) (beta r) r] at he
  rw [homogeneous_harmonic_radial_laplacian a k ha ha1 hk u Y eta hY hRay hEigen r hr,
    homogeneous_harmonic_euler a k ha ha1 hk u Y hYs r] at he
  exact he

/-- The strong generator equation becomes the exact two-channel radial
system under every explicit spherical harmonic test. -/
theorem homogeneous_generator_harmonic_channels (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q : HomogeneousY a k) (Q : ℝ → ℂ)
    (hq : ∀ x : E, homogeneousPhysicalCLM a k ha ha1 hk q x = Q ‖x‖)
    (w z : HomogeneousY a k × HomogeneousY a k)
    (hw : HasDerivWithinAt (fun t : ℝ =>
      homogeneousComplexLinearizedStep a b k ha ha1 hk m q t.toNNReal w) z (Ici 0) 0)
    (Y : E → ℂ) (eta : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(eta / (‖x‖ ^ 2 : ℝ)) * Y x) :
    let P := fun f : HomogeneousY a k => fun x : E => homogeneousPhysicalCLM a k ha ha1 hk f x
    let A := fun f : HomogeneousY a k => harmonicAngularCoefficient Y (P f)
    let D := fun r : ℝ => ((m + 1 : ℕ) : ℂ) * Q r ^ m * star (Q r) ^ m
    let C := fun r : ℝ => (m : ℂ) * Q r ^ (m + 1) * star (Q r) ^ (m - 1)
    ContDiff ℝ 2 (A w.1) ∧ ContDiff ℝ 2 (A w.2) ∧ ∀ r : ℝ, 0 < r →
      (A z.1 r = Complex.I * (deriv (deriv (A w.1)) r +
        ((11 / r : ℝ) : ℂ) * deriv (A w.1) r - eta / (r ^ 2 : ℝ) * A w.1 r) -
        (r / 2 : ℝ) * deriv (A w.1) r + (-(a : ℂ) + Complex.I * (b : ℂ)) * A w.1 r -
        Complex.I * (D r * A w.1 r + C r * A w.2 r)) ∧
      (A z.2 r = -Complex.I * (deriv (deriv (A w.2)) r +
        ((11 / r : ℝ) : ℂ) * deriv (A w.2) r - eta / (r ^ 2 : ℝ) * A w.2 r) -
        (r / 2 : ℝ) * deriv (A w.2) r + (-(a : ℂ) - Complex.I * (b : ℂ)) * A w.2 r +
        Complex.I * (star (D r) * A w.2 r + star (C r) * A w.1 r)) := by
  let P := fun f : HomogeneousY a k => fun x : E => homogeneousPhysicalCLM a k ha ha1 hk f x
  let A := fun f : HomogeneousY a k => harmonicAngularCoefficient Y (P f)
  let D := fun r : ℝ => ((m + 1 : ℕ) : ℂ) * Q r ^ m * star (Q r) ^ m
  let C := fun r : ℝ => (m : ℂ) * Q r ^ (m + 1) * star (Q r) ^ (m - 1)
  have hYs := continuous_harmonicSphere Y hY
  refine ⟨homogeneous_harmonic_contDiff a k ha ha1 hk w.1 Y hYs,
    homogeneous_harmonic_contDiff a k ha ha1 hk w.2 Y hYs, ?_⟩
  obtain ⟨_, _, hpde⟩ := homogeneous_generator_classical_channels a b k ha ha1 hk m q w z hw
  intro r hr
  constructor
  · have hs : ∀ x : E, P z.1 x =
        Complex.I * Δ (P w.1) x + (-(1 / 2 : ℂ)) * fderiv ℝ (P w.1) x x +
        (-(a : ℂ) + Complex.I * (b : ℂ) - Complex.I * D ‖x‖) * P w.1 x +
        (-Complex.I * C ‖x‖) * P w.2 x := by
      intro x
      have hx := (hpde x).1
      dsimp only at hx
      rw [hq] at hx
      dsimp only [P, D, C]
      rw [hx]
      ring
    have he := homogeneous_harmonic_project_equation a k ha ha1 hk w.1 w.2 (P z.1)
      Y eta Complex.I (-(1 / 2 : ℂ))
      (fun t => -(a : ℂ) + Complex.I * (b : ℂ) - Complex.I * D t)
      (fun t => -Complex.I * C t) hY hRay hEigen hs r hr
    dsimp only [A, P, D, C] at he ⊢
    rw [he]
    push_cast
    ring
  · have hs : ∀ x : E, P z.2 x =
        -Complex.I * Δ (P w.2) x + (-(1 / 2 : ℂ)) * fderiv ℝ (P w.2) x x +
        (-(a : ℂ) - Complex.I * (b : ℂ) + Complex.I * star (D ‖x‖)) * P w.2 x +
        (Complex.I * star (C ‖x‖)) * P w.1 x := by
      intro x
      have hx := (hpde x).2
      dsimp only at hx
      rw [hq] at hx
      dsimp only [P, D, C]
      rw [hx]
      ring
    have he := homogeneous_harmonic_project_equation a k ha ha1 hk w.2 w.1 (P z.2)
      Y eta (-Complex.I) (-(1 / 2 : ℂ))
      (fun t => -(a : ℂ) - Complex.I * (b : ℂ) + Complex.I * star (D t))
      (fun t => Complex.I * star (C t)) hY hRay hEigen hs r hr
    dsimp only [A, P, D, C] at he ⊢
    rw [he]
    push_cast
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicEigenmode
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The radial equation of an actual semigroup eigenvector -/

open Set
open scoped ContDiff Laplacian NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_eigenvector_harmonic_channels (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q : HomogeneousY a k) (Q : ℝ → ℂ)
    (hq : ∀ x : E, homogeneousPhysicalCLM a k ha ha1 hk q x = Q ‖x‖)
    (w : HomogeneousY a k × HomogeneousY a k) (lam : ℂ)
    (hw : ∀ t : ℝ≥0, homogeneousComplexLinearizedStep a b k ha ha1 hk m q t w =
      Complex.exp (((t : ℝ) : ℂ) * lam) • w)
    (Y : E → ℂ) (eta : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(eta / (‖x‖ ^ 2 : ℝ)) * Y x) :
    let f := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk w.1 x)
    let g := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk w.2 x)
    ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧ IsHarmonicRadialEigenpair a b m Q eta lam f g := by
  have hd := hasDerivWithinAt_semigroup_eigenvector
    (homogeneousComplexLinearizedStep a b k ha ha1 hk m q) lam w hw
  obtain ⟨hf, hg, he⟩ := homogeneous_generator_harmonic_channels
    a b k ha ha1 hk m q Q hq w (lam • w) hd Y eta hY hRay hEigen
  refine ⟨hf, hg, ?_⟩
  intro r hr
  have h := he r hr
  simpa only [Prod.smul_fst, Prod.smul_snd, homogeneous_harmonic_smul] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth exterior regularity of projected eigenfunctions

The C² angular coefficients satisfy a smooth first-order system away from
zero. The ODE regularity theorem supplies all higher derivatives.
-/

open Set
open scoped ContDiff

namespace DefocusingNLS

local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem harmonicRadialState_hasDerivAt (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta lam : ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialEigenpair a b m Q eta lam f g) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (harmonicRadialState f g)
      (spectralPhysicalCircularField (-2 * (a : ℂ) + 2 * Complex.I * (b : ℂ) - 2 * lam)
        (-2 * (a : ℂ) - 2 * Complex.I * (b : ℂ) - 2 * lam) eta m (Q r) r
        (harmonicRadialState f g r)) r := by
  have hfd := ((hf.deriv' : ContDiff ℝ 1 (deriv f)).differentiable one_ne_zero r).hasDerivAt
  have hgd := ((hg.deriv' : ContDiff ℝ 1 (deriv g)).differentiable one_ne_zero r).hasDerivAt
  have hd := (((hf.differentiable (by norm_num) r).hasDerivAt.prodMk hfd).prodMk
    ((hg.differentiable (by norm_num) r).hasDerivAt.prodMk hgd))
  apply hd.congr_deriv
  obtain ⟨hp, hm⟩ := heq r hr
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient]
    push_cast at hp ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) Complex.I * hp
  · rfl
  · dsimp only [harmonicRadialState, spectralPhysicalCircularField,
      spectralDiagonalCoefficient, spectralCrossCoefficient]
    push_cast at hm ⊢
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) -Complex.I * hm

theorem spectralPhysicalCircularField_contDiffOn (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (s : Set ℝ) (hQ : ContDiffOn ℝ ∞ Q s)
    (hs : ∀ r ∈ s, r ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
      spectralPhysicalCircularField νp νm eta m (Q p.1) p.1 p.2) (s ×ˢ univ) := by
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (p.1 : ℂ)) (s ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiff_fst.contDiffOn
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => Q p.1) (s ×ˢ univ) :=
    hQ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hr0 (p : ℝ × E₄) (hp : p ∈ s ×ˢ univ) : (p.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hs p.1 hp.1)
  have h11 : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => 11 / (p.1 : ℂ)) (s ×ˢ univ) := by
    simpa only [div_eq_mul_inv] using
      (contDiffOn_const.mul (hr.inv hr0) : ContDiffOn ℝ ∞
        (fun p : ℝ × E₄ => 11 * (p.1 : ℂ)⁻¹) (s ×ˢ univ))
  have hη : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => eta / (p.1 : ℂ) ^ 2) (s ×ˢ univ) := by
    simpa only [div_eq_mul_inv] using
      (contDiffOn_const.mul ((hr.pow 2).inv (fun p hp => pow_ne_zero 2 (hr0 p hp))) :
        ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => eta * ((p.1 : ℂ) ^ 2)⁻¹) (s ×ˢ univ))
  have hI : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => Complex.I * (p.1 : ℂ) / 2)
      (s ×ˢ univ) := (contDiffOn_const.mul hr).div_const (2 : ℂ)
  have hqs : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => star (Q p.1)) (s ×ˢ univ) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hq
  have hD := ((contDiffOn_const.mul (hq.pow m)).mul (hqs.pow m) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
      ((m + 1 : ℕ) : ℂ) * Q p.1 ^ m * star (Q p.1) ^ m) (s ×ˢ univ))
  have hC := ((contDiffOn_const.mul (hq.pow (m + 1))).mul (hqs.pow (m - 1)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ =>
      (m : ℂ) * Q p.1 ^ (m + 1) * star (Q p.1) ^ (m - 1)) (s ×ˢ univ))
  have hDs := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hD
  have hCs := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn hC
  have hf₀ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.1.1) (s ×ˢ univ) := by fun_prop
  have hf₁ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.1.2) (s ×ˢ univ) := by fun_prop
  have hg₀ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.2.1) (s ×ˢ univ) := by fun_prop
  have hg₁ : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.2.2) (s ×ˢ univ) := by fun_prop
  exact (hf₁.prodMk ((((h11.add hI).neg.mul hf₁).sub
    ((contDiffOn_const.sub hη).mul hf₀)).add (hD.mul hf₀) |>.add (hC.mul hg₀))).prodMk
    (hg₁.prodMk ((((h11.sub hI).neg.mul hg₁).sub
    ((contDiffOn_const.sub hη).mul hg₀)).add (hDs.mul hg₀) |>.add (hCs.mul hf₀)))

theorem harmonicRadialEigenpair_contDiffOn (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta lam : ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (heq : IsHarmonicRadialEigenpair a b m Q eta lam f g)
    (R : ℝ) (hR : 0 ≤ R) (hQ : ContDiffOn ℝ ∞ Q (Ioi R)) :
    ContDiffOn ℝ ∞ f (Ioi R) ∧ ContDiffOn ℝ ∞ g (Ioi R) := by
  have hstate : ContDiffOn ℝ ∞ (harmonicRadialState f g) (Ioi R) := by
    intro r hr
    simp only [mem_Ioi] at hr
    let α := (R + r) / 2
    let β := r + 1
    have hα : R < α := by dsimp only [α] <;> linarith
    have hαr : α < r := by dsimp only [α] <;> linarith
    have hrβ : r < β := by dsimp only [β] <;> linarith
    have hsub : Icc α β ⊆ Ioi R := fun t ht => hα.trans_le ht.1
    have hv : ContDiffOn ℝ ∞ (harmonicRadialState f g) (Icc α β) := by
      apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
        (f := fun t U => spectralPhysicalCircularField
          (-2 * (a : ℂ) + 2 * Complex.I * (b : ℂ) - 2 * lam)
          (-2 * (a : ℂ) - 2 * Complex.I * (b : ℂ) - 2 * lam) eta m (Q t) t U)
        (u := (univ : Set E₄))
      · exact spectralPhysicalCircularField_contDiffOn _ _ eta m Q _ (hQ.mono hsub)
          (fun t ht => (hR.trans_lt (hsub ht)).ne')
      · intro t ht
        exact (harmonicRadialState_hasDerivAt a b m Q f g eta lam hf hg heq t
          (hR.trans_lt (hsub ht))).hasDerivWithinAt
      · exact fun _ _ => mem_univ _
    exact (hv.contDiffAt (Icc_mem_nhds hαr hrβ)).contDiffWithinAt
  exact ⟨hstate.fst.fst, hstate.snd.fst⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFiniteUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward uniqueness on a finite radial annulus, used for regular spectral columns. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectral_zero_on_annulus (Z Z' : ℝ → E₄) (L R B : ℝ)
    (hZ : ContinuousOn Z (Icc L R))
    (hD : ∀ r ∈ Icc L R, HasDerivAt Z (Z' r) r)
    (hB : ∀ r ∈ Icc L R, ‖Z' r‖ ≤ B*‖Z r‖)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  let V : ℝ → E₄ := fun t => Z (R-t)
  let V' : ℝ → E₄ := fun t => -Z' (R-t)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (R-r)) : R-t ∈ Icc L R := by
    constructor <;> linarith [hr.1,ht.1,ht.2]
  have hc : ContinuousOn V (Icc 0 (R-r)) := hZ.comp
    (continuous_const.sub continuous_id).continuousOn hmem
  have hd : ∀ t ∈ Ico 0 (R-r), HasDerivWithinAt V (V' t) (Ici t) t := by
    intro t ht
    have hh := (hD (R-t) (hmem t ⟨ht.1,ht.2.le⟩)).scomp t ((hasDerivAt_id t).const_sub R)
    simpa only [V,V',Function.comp_def,neg_one_smul] using! hh.hasDerivWithinAt
  have hb : ∀ t ∈ Ico 0 (R-r), ‖V' t‖ ≤ B*‖V t‖+0 := by
    intro t ht
    simpa only [V,V',norm_neg,add_zero] using hB (R-t) (hmem t ⟨ht.1,ht.2.le⟩)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖V 0‖ ≤ 0 by simp [V,hz]) hb (R-r) ⟨by linarith [hr.2],le_rfl⟩
  have he : gronwallBound 0 B 0 (R-r)=0 := by
    by_cases hB0 : B=0 <;> simp [gronwallBound,hB0]
  rw [sub_zero,he] at h
  apply norm_le_zero_iff.mp
  simpa only [V,sub_sub_cancel] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness of the regular four-component equation on an annulus away from zero. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem fourTerm_bound (k A B c u v w : ℂ) (M : ℝ)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖-k*u+A*v+B*w-c*v‖ ≤ (‖k‖+‖A‖+‖B‖+‖c‖)*M := by
  calc
    _ ≤ (‖-k*u‖+‖A*v‖+‖B*w‖)+‖c*v‖ :=
      (norm_sub_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ = ‖k‖*‖u‖+‖A‖*‖v‖+‖B‖*‖w‖+‖c‖*‖v‖ := by simp only [norm_mul,norm_neg]
    _ ≤ ‖k‖*M+‖A‖*M+‖B‖*M+‖c‖*M := by gcongr
    _ = _ := by ring

theorem spectralRegularField_norm (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z : E₄) :
    ‖spectralRegularField d A B cp cm r Z‖ ≤ spectralRegularFieldBound d A B cp cm r*‖Z‖ := by
  have hpv := (norm_fst_le Z.1).trans (norm_fst_le Z)
  have hpd := (norm_snd_le Z.1).trans (norm_fst_le Z)
  have hmv := (norm_fst_le Z.2).trans (norm_snd_le Z)
  have hmd := (norm_snd_le Z.2).trans (norm_snd_le Z)
  have hp := fourTerm_bound ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)
    A B cp Z.1.2 Z.1.1 Z.2.1 ‖Z‖ hpd hpv hmv
  have hm := fourTerm_bound ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)
    (star A) (star B) cm Z.2.2 Z.2.1 Z.1.1 ‖Z‖ hmd hmv hpv
  simp only [norm_star] at hm
  have hb : 1 ≤ spectralRegularFieldBound d A B cp cm r := by
    unfold spectralRegularFieldBound
    linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),
      norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),
      norm_nonneg A,norm_nonneg B,norm_nonneg cp,norm_nonneg cm]
  apply max_le <;> apply max_le
  · exact hpd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · exact hp.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),norm_nonneg cm])
  · exact hmd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · have he : -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1=
      -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star A*Z.2.1+star B*Z.1.1-cm*Z.2.1 := by ring
    change ‖-((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1‖ ≤ _
    rw [he]
    exact hm.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),norm_nonneg cp])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HarmonicRadialNonvanishing
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero classical harmonic eigenmode cannot vanish on an origin interval. -/

open Set Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalCircularField_regular (νp νm η : ℂ) (m : ℕ)
    (Q : ℂ) (r : ℝ) (Z : E₄) :
    spectralPhysicalCircularField νp νm η m Q r Z=
      spectralRegularField 11 (spectralDiagonalCoefficient m Q) (spectralCrossCoefficient m Q)
        (-Complex.I*νp/2-η/(r : ℂ)^2) (Complex.I*νm/2-η/(r : ℂ)^2) r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralPhysicalCircularField,spectralRegularField] <;> ring

theorem spectralPhysicalCircularField_bounded_on (νp νm η : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (L R : ℝ) (hL : 0 < L) (hQ : ContinuousOn Q (Icc L R)) :
    ∃ C : ℝ, ∀ r ∈ Icc L R, ∀ Z : E₄,
      ‖spectralPhysicalCircularField νp νm η m (Q r) r Z‖ ≤ C*‖Z‖ := by
  have hr : ContinuousOn (fun r : ℝ => (r : ℂ)) (Icc L R) := Complex.continuous_ofReal.continuousOn
  have hn (r : ℝ) (hr : r ∈ Icc L R) : (r : ℂ) ≠ 0 := by exact_mod_cast (hL.trans_le hr.1).ne'
  have hk : ContinuousOn (fun r : ℝ => 11/(r : ℂ)) (Icc L R) := continuousOn_const.div hr hn
  have hi : ContinuousOn (fun r : ℝ => Complex.I*(r : ℂ)/2) (Icc L R) := by fun_prop
  have he : ContinuousOn (fun r : ℝ => η/(r : ℂ)^2) (Icc L R) :=
    continuousOn_const.div (hr.pow 2) (fun r hr => pow_ne_zero _ (hn r hr))
  have hD : ContinuousOn (fun r => spectralDiagonalCoefficient m (Q r)) (Icc L R) := by
    unfold spectralDiagonalCoefficient
    fun_prop
  have hC : ContinuousOn (fun r => spectralCrossCoefficient m (Q r)) (Icc L R) := by
    unfold spectralCrossCoefficient
    fun_prop
  have hb : ContinuousOn (fun r => spectralRegularFieldBound 11
      (spectralDiagonalCoefficient m (Q r)) (spectralCrossCoefficient m (Q r))
      (-Complex.I*νp/2-η/(r : ℂ)^2) (Complex.I*νm/2-η/(r : ℂ)^2) r) (Icc L R) := by
    unfold spectralRegularFieldBound
    exact ((((((continuousOn_const.add (hk.add hi).norm).add (hk.sub hi).norm).add
      hD.norm).add hC.norm).add (continuousOn_const.sub he).norm).add
      (continuousOn_const.sub he).norm)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine ⟨C,fun r hr Z => ?_⟩
  rw [spectralPhysicalCircularField_regular]
  apply (spectralRegularField_norm 11 _ _ _ _ r Z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC r hr)

theorem harmonicRadialState_zero_of_zero (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (t : ℝ) (ht : 0 < t) (hz : harmonicRadialState f g t=0)
    (r : ℝ) (hr : 0 < r) : harmonicRadialState f g r=0 := by
  let Z := harmonicRadialState f g
  let A := spectralPhysicalCircularField (-2*(a : ℂ)+2*Complex.I*(b : ℂ)-2*lam)
    (-2*(a : ℂ)-2*Complex.I*(b : ℂ)-2*lam) η m
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt Z (A (Q x) x (Z x)) x :=
    harmonicRadialState_hasDerivAt a b m Q f g η lam hf hg he x hx
  have hc : Continuous Z :=
    (hf.continuous.prodMk (hf.continuous_deriv (by norm_num))).prodMk
      (hg.continuous.prodMk (hg.continuous_deriv (by norm_num)))
  by_cases hrt : r ≤ t
  · obtain ⟨C,hC⟩ := spectralPhysicalCircularField_bounded_on _ _ η m Q r t hr
      (hQ.mono (fun x hx => hr.trans_le hx.1))
    exact spectral_zero_on_annulus Z (fun x => A (Q x) x (Z x)) r t C hc.continuousOn
      (fun x hx => hd x (hr.trans_le hx.1)) (fun x hx => hC x hx (Z x)) hz r ⟨le_rfl,hrt⟩
  · have htr : t ≤ r := le_of_not_ge hrt
    obtain ⟨C,hC⟩ := spectralPhysicalCircularField_bounded_on _ _ η m Q t r ht
      (hQ.mono (fun x hx => ht.trans_le hx.1))
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc.continuousOn
      (fun x hx => (hd x (ht.trans_le hx.1)).hasDerivWithinAt) hz
      (fun x hx => hC x ⟨hx.1,hx.2.le⟩ (Z x)) r ⟨htr,le_rfl⟩

theorem harmonicRadialEigenpair_nonzero_on_ball (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (η lam : ℂ) (hQ : ContinuousOn Q (Ioi 0)) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam f g)
    (hne : ∃ r : ℝ, 0 < r ∧ (f r ≠ 0 ∨ g r ≠ 0)) (R : ℝ) (hR : 0 < R) :
    ∃ r ∈ Ioc 0 R, f r ≠ 0 ∨ g r ≠ 0 := by
  by_contra h
  push Not at h
  have hzero (r : ℝ) (hr : r ∈ Ioc 0 R) : f r=0 ∧ g r=0 := by
    have hh := h r hr
    tauto
  let t := R/2
  have ht : t ∈ Ioo 0 R := by dsimp [t]; constructor <;> linarith
  have hfe : f =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hzero r ⟨hr.1,hr.2.le⟩).1
  have hge : g =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hzero r ⟨hr.1,hr.2.le⟩).2
  have hz : harmonicRadialState f g t=0 := by
    simp only [harmonicRadialState,hfe.eq_of_nhds,hge.eq_of_nhds,
      hfe.deriv_eq,hge.deriv_eq,deriv_const]
    rfl
  obtain ⟨r,hr,hn⟩ := hne
  have hh := harmonicRadialState_zero_of_zero a b m Q f g η lam hQ hf hg he t ht.1 hz r hr
  rcases hn with hn | hn
  · exact hn (congrArg (fun Z : E₄ => Z.1.1) hh)
  · exact hn (congrArg (fun Z : E₄ => Z.2.1) hh)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolynomialFunction_C _root_.OAI.DefocusingNLS.physicalPolynomialFunction_C_eq _root_.OAI.DefocusingNLS.physicalPolynomialFunction_X _root_.OAI.DefocusingNLS.physicalPolynomialFunction_X_eq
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

theorem physicalPolynomialLaplacian_apply (p : PhysicalRealPolynomial) :
    physicalPolynomialLaplacian p = ∑ i : Fin 12, pderiv i (pderiv i p) := by
  simp [physicalPolynomialLaplacian]

theorem pderiv_physicalRadiusPolynomial (i : Fin 12) :
    pderiv i physicalRadiusPolynomial = 2 * X i := by
  classical
  simp [physicalRadiusPolynomial, map_sum, pderiv_X, Pi.single_apply]

theorem physicalPolynomialLaplacian_radius :
    physicalPolynomialLaplacian physicalRadiusPolynomial = 24 := by
  have htwo (i : Fin 12) : pderiv i (2 : PhysicalRealPolynomial) = 0 := by
    simpa only [map_ofNat] using (pderiv_C (i := i) (a := (2 : ℝ)))
  rw [physicalPolynomialLaplacian_apply]
  simp [pderiv_physicalRadiusPolynomial, htwo]
  norm_num

theorem physicalRadiusPolynomial_homogeneous : physicalRadiusPolynomial.IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact MvPolynomial.isHomogeneous_X_pow i 2

theorem physicalPolynomialLaplacian_mul (p q : PhysicalRealPolynomial) :
    physicalPolynomialLaplacian (p * q) =
      physicalPolynomialLaplacian p * q + p * physicalPolynomialLaplacian q +
        2 * ∑ i : Fin 12, pderiv i p * pderiv i q := by
  simp only [physicalPolynomialLaplacian_apply]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul, map_add]
  ring

theorem physicalPolynomialLaplacian_radius_mul (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) :
    physicalPolynomialLaplacian (physicalRadiusPolynomial * p) =
      physicalRadiusPolynomial * physicalPolynomialLaplacian p + (4 * n + 24) • p := by
  rw [physicalPolynomialLaplacian_mul, physicalPolynomialLaplacian_radius]
  have hcross : (∑ i : Fin 12, pderiv i physicalRadiusPolynomial * pderiv i p) =
      2 * (n • p) := by
    simp only [pderiv_physicalRadiusPolynomial, mul_assoc, ← Finset.mul_sum,
      hp.sum_X_mul_pderiv]
  rw [hcross]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem physicalPolynomialLaplacian_homogeneous (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) :
    (physicalPolynomialLaplacian p).IsHomogeneous (n - 2) := by
  rw [physicalPolynomialLaplacian_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  simpa only [Nat.sub_sub] using hp.pderiv.pderiv (i := i)

theorem physicalPolynomialLaplacian_radius_pow_mul (p : PhysicalRealPolynomial)
    (n j : ℕ) (hp : p.IsHomogeneous n) :
    physicalPolynomialLaplacian (physicalRadiusPolynomial ^ (j + 1) * p) =
      physicalRadiusPolynomial ^ (j + 1) * physicalPolynomialLaplacian p +
        (4 * (j + 1) * (n + j + 6)) • (physicalRadiusPolynomial ^ j * p) := by
  induction j with
  | zero =>
    simpa only [zero_add, add_zero, pow_one, pow_zero, one_mul,
      show 4 * 1 * (n + 0 + 6) = 4 * n + 24 by omega] using
      physicalPolynomialLaplacian_radius_mul p n hp
  | succ j ih =>
    have hp' : (physicalRadiusPolynomial ^ (j + 1) * p).IsHomogeneous
        (2 * (j + 1) + n) :=
      (physicalRadiusPolynomial_homogeneous.pow (j + 1)).mul hp
    calc
      _ = physicalPolynomialLaplacian
          (physicalRadiusPolynomial * (physicalRadiusPolynomial ^ (j + 1) * p)) := by
        rw [pow_succ']
        congr 1
        ring
      _ = physicalRadiusPolynomial *
          physicalPolynomialLaplacian (physicalRadiusPolynomial ^ (j + 1) * p) +
          (4 * (2 * (j + 1) + n) + 24) • (physicalRadiusPolynomial ^ (j + 1) * p) :=
        physicalPolynomialLaplacian_radius_mul _ _ hp'
      _ = _ := by
        rw [ih]
        simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        rw [pow_succ' physicalRadiusPolynomial j, pow_succ' physicalRadiusPolynomial (j + 1)]
        ring

theorem physicalPolynomialLaplacian_low_degree (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) (hn : n ≤ 1) :
    physicalPolynomialLaplacian p = 0 := by
  rw [physicalPolynomialLaplacian_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hd : (pderiv i p).IsHomogeneous 0 := by
    simpa only [Nat.sub_eq_zero_of_le hn] using hp.pderiv (i := i)
  have he : pderiv i p = C ((pderiv i p).coeff 0) :=
    (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 12)).mpr hd)
  rw [he, pderiv_C]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cartesian realization of the algebraic polynomial Laplacian

This identifies the algebraic harmonic polynomials used in the sphere-density
argument with smooth Cartesian harmonic functions.
-/

open MvPolynomial
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem physicalPolynomialFunction_eval (p : PhysicalRealPolynomial) (x : E) :
    physicalPolynomialFunction p x = (MvPolynomial.eval (fun i => x i) p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq, Complex.ofReal_add]
  | mul_X p i hp =>
    simp only [map_mul, Pi.mul_apply, physicalPolynomialFunction_X, MvPolynomial.eval_X,
      Complex.ofReal_mul, hp]

theorem physicalPolynomialFunction_fderiv_basis (p : PhysicalRealPolynomial)
    (x : E) (i : Fin 12) :
    fderiv ℝ (physicalPolynomialFunction p) x (EuclideanSpace.basisFun (Fin 12) ℝ i) =
      physicalPolynomialFunction (pderiv i p) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [physicalPolynomialFunction_C_eq, pderiv_C]
    simp
  | add p q hp hq =>
    rw [map_add, fderiv_add ((physicalPolynomialFunction_contDiff p).differentiable
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x) ((physicalPolynomialFunction_contDiff q).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x)]
    simpa only [add_apply, map_add, Pi.add_apply] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    have hj : DifferentiableAt ℝ (physicalPolynomialFunction (X j)) x :=
      (physicalPolynomialFunction_contDiff (X j)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x
    have hx : fderiv ℝ (physicalPolynomialFunction (X j)) x =
        Complex.ofRealCLM.comp (EuclideanSpace.proj j) := by
      simpa only [physicalPolynomialFunction_X_eq, Function.comp_def, PiLp.proj_apply,
        Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj j).hasFDerivAt).fderiv
    rw [map_mul, fderiv_mul ((physicalPolynomialFunction_contDiff p).differentiable
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x) hj]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hx, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, PiLp.proj_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, pderiv_mul, pderiv_X,
      Pi.single_apply, map_add, map_mul, Pi.add_apply, Pi.mul_apply,
      physicalPolynomialFunction_X]
    split_ifs <;> simp_all <;> ring

theorem physicalPolynomialFunction_laplacian (p : PhysicalRealPolynomial) (x : E) :
    Δ (physicalPolynomialFunction p) x =
      physicalPolynomialFunction (physicalPolynomialLaplacian p) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ), physicalPolynomialLaplacian_apply, map_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [radial_second_directional_eq _ x _
    ((physicalPolynomialFunction_contDiff p).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt]
  simp only [physicalPolynomialFunction_fderiv_basis]

theorem physicalPolynomialFunction_euler (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) (x : E) :
    fderiv ℝ (physicalPolynomialFunction p) x x =
      (n : ℂ) * physicalPolynomialFunction p x := by
  rw [← radial_basis_derivative_contraction]
  simp_rw [EuclideanSpace.inner_basisFun_real, physicalPolynomialFunction_fderiv_basis]
  have h := congrArg (fun q : PhysicalRealPolynomial => physicalPolynomialFunction q x)
    hp.sum_X_mul_pderiv
  simpa [nsmul_eq_mul] using h

theorem physicalPolynomialFunction_smul (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) (t : ℝ) (x : E) :
    physicalPolynomialFunction p (t • x) =
      (t : ℂ) ^ n * physicalPolynomialFunction p x := by
  rw [physicalPolynomialFunction_eval, physicalPolynomialFunction_eval, p.as_sum]
  simp only [map_sum, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hd,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialPowerCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real powers of the squared radius away from the origin -/

open Set Filter Topology
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem realPowerComplex_deriv (c s : ℝ) (hs : s ≠ 0) :
    deriv (fun t : ℝ => ((t ^ c : ℝ) : ℂ)) s = (c : ℂ) * (s ^ (c - 1) : ℝ) := by
  simpa only [Complex.ofReal_mul] using
    (Real.hasDerivAt_rpow_const (p := c) (Or.inl hs)).ofReal_comp.deriv

theorem realPowerComplex_deriv_two (c s : ℝ) (hs : s ≠ 0) :
    deriv (deriv (fun t : ℝ => ((t ^ c : ℝ) : ℂ))) s =
      (c : ℂ) * ((c - 1 : ℝ) : ℂ) * (s ^ ((c - 1) - 1) : ℝ) := by
  have he : deriv (fun t : ℝ => ((t ^ c : ℝ) : ℂ)) =ᶠ[𝓝 s]
      (fun t : ℝ => (c : ℂ) * (t ^ (c - 1) : ℝ)) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact realPowerComplex_deriv c t ht
  rw [he.deriv_eq]
  simpa only [Complex.ofReal_mul, mul_assoc] using
    ((Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl hs)).ofReal_comp.const_mul
      (c : ℂ)).deriv

theorem physicalRadiusPower_fderiv (c : ℝ) (x v : E) (hx : x ≠ 0) :
    fderiv ℝ (physicalRadiusPower c) x v =
      2 * (c : ℂ) * (inner ℝ x v : ℂ) / (‖x‖ ^ 2 : ℝ) * physicalRadiusPower c x := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  change fderiv ℝ (fun y : E => (((‖y‖ ^ 2) ^ c : ℝ) : ℂ)) x v = _
  rw [radialSquareLift_fderiv _ x v
    ((realPowerComplex_contDiffAt c _ hs).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    realPowerComplex_deriv c _ hs, Real.rpow_sub_one hs]
  simp only [physicalRadiusPower, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

theorem physicalRadiusPower_laplacian (c : ℝ) (x : E) (hx : x ≠ 0) :
    Δ (physicalRadiusPower c) x =
      (4 * (c : ℂ) * ((c + 5 : ℝ) : ℂ) / (‖x‖ ^ 2 : ℝ)) *
        physicalRadiusPower c x := by
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hsc : ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  change Δ (fun y : E => (((‖y‖ ^ 2) ^ c : ℝ) : ℂ)) x = _
  rw [radialSquareLift_laplacian _ x
    ((realPowerComplex_contDiffAt c _ hs).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)),
    realPowerComplex_deriv c _ hs, realPowerComplex_deriv_two c _ hs,
    Real.rpow_sub_one hs (c - 1), Real.rpow_sub_one hs c]
  simp only [physicalRadiusPower, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_pow]
  field_simp [hsc]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicDecomposition
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolynomialFunction_C _root_.OAI.DefocusingNLS.physicalPolynomialFunction_C_eq _root_.OAI.DefocusingNLS.physicalPolynomialFunction_X _root_.OAI.DefocusingNLS.physicalPolynomialFunction_X_eq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Algebraic harmonic decomposition

A homogeneous polynomial is a homogeneous harmonic polynomial plus the
squared radius times a polynomial of two lower degrees. The preimage is
constructed by induction, using the positive radius-power coefficient.
-/

open MvPolynomial

namespace DefocusingNLS

theorem physicalPolynomialLaplacian_radius_preimage (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) (j : ℕ) :
    ∃ q : PhysicalRealPolynomial, q.IsHomogeneous n ∧
      physicalPolynomialLaplacian (physicalRadiusPolynomial ^ (j + 1) * q) =
        physicalRadiusPolynomial ^ j * p := by
  induction n using Nat.strong_induction_on generalizing p j with
  | h n ih =>
    let c : ℝ := (4 * (j + 1) * (n + j + 6) : ℕ)
    have hc : c ≠ 0 := by dsimp only [c] <;> positivity
    by_cases hn : n ≤ 1
    · refine ⟨c⁻¹ • p, (homogeneousSubmodule (Fin 12) ℝ n).smul_mem _ hp, ?_⟩
      rw [mul_smul_comm, map_smul, physicalPolynomialLaplacian_radius_pow_mul p n j hp,
        physicalPolynomialLaplacian_low_degree p n hp hn, mul_zero, zero_add]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      change c⁻¹ • (c • (physicalRadiusPolynomial ^ j * p)) = _
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    · obtain ⟨q₁, hq₁, hDq₁⟩ := ih (n - 2) (by omega)
        (physicalPolynomialLaplacian p) (physicalPolynomialLaplacian_homogeneous p n hp)
        (j + 1)
      have hRq₁ : (physicalRadiusPolynomial * q₁).IsHomogeneous n := by
        convert physicalRadiusPolynomial_homogeneous.mul hq₁ using 1
        all_goals try with_reducible_and_instances rfl
        omega
      let q := c⁻¹ • (p - physicalRadiusPolynomial * q₁)
      refine ⟨q, (homogeneousSubmodule (Fin 12) ℝ n).smul_mem _ (hp.sub hRq₁), ?_⟩
      have hqeq : physicalRadiusPolynomial ^ (j + 1) * q = c⁻¹ •
          (physicalRadiusPolynomial ^ (j + 1) * p -
            physicalRadiusPolynomial ^ (j + 2) * q₁) := by
        dsimp only [q]
        rw [mul_smul_comm, mul_sub]
        congr 2
        rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
        ring
      rw [hqeq, map_smul, map_sub, physicalPolynomialLaplacian_radius_pow_mul p n j hp,
        hDq₁]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      change c⁻¹ • (physicalRadiusPolynomial ^ (j + 1) * physicalPolynomialLaplacian p +
        c • (physicalRadiusPolynomial ^ j * p) -
        physicalRadiusPolynomial ^ (j + 1) * physicalPolynomialLaplacian p) = _
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem physicalPolynomial_harmonic_decomposition (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) :
    ∃ h q : PhysicalRealPolynomial, h.IsHomogeneous n ∧
      physicalPolynomialLaplacian h = 0 ∧ q.IsHomogeneous (n - 2) ∧
      p = h + physicalRadiusPolynomial * q := by
  by_cases hn : n ≤ 1
  · exact ⟨p, 0, hp, physicalPolynomialLaplacian_low_degree p n hp hn,
      isHomogeneous_zero (Fin 12) ℝ (n - 2), by simp⟩
  obtain ⟨q, hq, hDq⟩ := physicalPolynomialLaplacian_radius_preimage
    (physicalPolynomialLaplacian p) (n - 2) (physicalPolynomialLaplacian_homogeneous p n hp) 0
  simp only [zero_add, pow_one, pow_zero, one_mul] at hDq
  have hRq : (physicalRadiusPolynomial * q).IsHomogeneous n := by
    convert physicalRadiusPolynomial_homogeneous.mul hq using 1
    all_goals try with_reducible_and_instances rfl
    omega
  refine ⟨p - physicalRadiusPolynomial * q, q, hp.sub hRq, ?_, hq, ?_⟩
  · rw [map_sub, hDq, sub_self]
  · ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpherePolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial moments separate continuous functions on the physical sphere

Coordinate polynomials are dense by Stone-Weierstrass. This is the first
step toward detecting a nonzero spherical harmonic coefficient.
-/

open MeasureTheory Set

namespace DefocusingNLS

theorem physicalSpherePolynomial_apply (p : MvPolynomial (Fin 12) ℝ)
    (z : PhysicalUnitSphere) :
    physicalSpherePolynomial p z = MvPolynomial.eval (fun i => z.1 i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [physicalSpherePolynomial]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, ContinuousMap.mul_apply, physicalSpherePolynomial_X,
      physicalSphereCoordinate, ContinuousMap.coe_mk, hp, MvPolynomial.eval_X]

theorem physicalSpherePolynomial_separates : physicalSpherePolynomial.range.SeparatesPoints := by
  intro x y hxy
  have hcoord : ∃ i : Fin 12, x.1 i ≠ y.1 i := by
    by_contra! h
    apply hxy
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hcoord
  refine ⟨physicalSphereCoordinate i, ⟨physicalSphereCoordinate i, ?_, rfl⟩, hi⟩
  exact ⟨MvPolynomial.X i, physicalSpherePolynomial_X i⟩

theorem physicalSpherePolynomial_dense :
    physicalSpherePolynomial.range.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    physicalSpherePolynomial.range physicalSpherePolynomial_separates

theorem physicalSphere_real_eq_zero_of_polynomial_moments (f : C(PhysicalUnitSphere, ℝ))
    (hf : ∀ p : MvPolynomial (Fin 12) ℝ,
      ∫ z, physicalSpherePolynomial p z * f z ∂physicalSphereMeasure = 0) : f = 0 := by
  let L : C(PhysicalUnitSphere, ℝ) →L[ℝ] Lp ℝ 2 physicalSphereMeasure :=
    ContinuousMap.toLp 2 physicalSphereMeasure ℝ
  have hclosed : IsClosed {g : C(PhysicalUnitSphere, ℝ) | inner ℝ (L f) (L g) = 0} :=
    isClosed_eq (continuous_const.inner L.continuous) continuous_const
  have hrange : (physicalSpherePolynomial.range : Set C(PhysicalUnitSphere, ℝ)) ⊆
      {g | inner ℝ (L f) (L g) = 0} := by
    rintro g ⟨p, rfl⟩
    change inner ℝ (L f) (L (physicalSpherePolynomial p)) = 0
    simpa only [L, ContinuousMap.inner_toLp, RCLike.conj_to_real] using hf p
  have hmem : f ∈ closure (physicalSpherePolynomial.range : Set C(PhysicalUnitSphere, ℝ)) := by
    change f ∈ physicalSpherePolynomial.range.topologicalClosure
    rw [physicalSpherePolynomial_dense]
    trivial
  have hself := closure_minimal hrange hclosed hmem
  have hzero : L f = 0 := (inner_self_eq_zero).mp hself
  let : physicalSphereMeasure.IsOpenPosMeasure := by
    unfold physicalSphereMeasure
    first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)
  apply ContinuousMap.toLp_injective (p := 2) physicalSphereMeasure (𝕜 := ℝ)
  simpa only [map_zero] using hzero

theorem physicalSphere_eq_zero_of_polynomial_moments (f : C(PhysicalUnitSphere, ℂ))
    (hf : ∀ p : MvPolynomial (Fin 12) ℝ,
      ∫ z, (physicalSpherePolynomial p z : ℂ) * f z ∂physicalSphereMeasure = 0) : f = 0 := by
  let fr : C(PhysicalUnitSphere, ℝ) := ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(PhysicalUnitSphere, ℝ) := ⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩
  have hint (p : MvPolynomial (Fin 12) ℝ) :
      Integrable (fun z => (physicalSpherePolynomial p z : ℂ) * f z) physicalSphereMeasure :=
    ((Complex.continuous_ofReal.comp (physicalSpherePolynomial p).continuous).mul
      f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : fr = 0 := physicalSphere_real_eq_zero_of_polynomial_moments fr (by
    intro p
    have h := (integral_re (hint p)).trans (congrArg Complex.re (hf p))
    change (∫ z, ((physicalSpherePolynomial p z : ℂ) * f z).re ∂physicalSphereMeasure) =
      (0 : ℂ).re at h
    simpa only [fr, ContinuousMap.coe_mk, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using h)
  have hi : fi = 0 := physicalSphere_real_eq_zero_of_polynomial_moments fi (by
    intro p
    have h := (integral_im (hint p)).trans (congrArg Complex.im (hf p))
    change (∫ z, ((physicalSpherePolynomial p z : ℂ) * f z).im ∂physicalSphereMeasure) =
      (0 : ℂ).im at h
    simpa only [fi, ContinuousMap.coe_mk, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] using h)
  ext z
  apply Complex.ext
  · exact congrArg (fun g : C(PhysicalUnitSphere, ℝ) => g z) hr
  · exact congrArg (fun g : C(PhysicalUnitSphere, ℝ) => g z) hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSphereHarmonicSpan
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Harmonic polynomial restrictions span the sphere polynomials -/

open Set MeasureTheory MvPolynomial

namespace DefocusingNLS

theorem physicalSpherePolynomial_radius :
    physicalSpherePolynomial physicalRadiusPolynomial = 1 := by
  ext z
  rw [physicalSpherePolynomial_apply]
  simp only [physicalRadiusPolynomial, map_sum, map_pow, MvPolynomial.eval_X,
    ContinuousMap.one_apply]
  rw [← EuclideanSpace.real_norm_sq_eq]
  have hz : ‖z.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [hz, one_pow]

theorem physicalSpherePolynomial_homogeneous_mem_span (p : PhysicalRealPolynomial)
    (n : ℕ) (hp : p.IsHomogeneous n) :
    physicalSpherePolynomial p ∈ physicalHarmonicPolynomialSpan := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n ≤ 1
    · apply Submodule.subset_span
      exact ⟨p, n, hp, physicalPolynomialLaplacian_low_degree p n hp hn, rfl⟩
    obtain ⟨h, q, hh, hDh, hq, he⟩ := physicalPolynomial_harmonic_decomposition p n hp
    rw [he, map_add, map_mul, physicalSpherePolynomial_radius, one_mul]
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨h, n, hh, hDh, rfl⟩
    · exact ih (n - 2) (by omega) q hq

theorem physicalSpherePolynomial_mem_harmonic_span (p : PhysicalRealPolynomial) :
    physicalSpherePolynomial p ∈ physicalHarmonicPolynomialSpan := by
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  apply Submodule.sum_mem
  intro n _
  exact physicalSpherePolynomial_homogeneous_mem_span _ n
    (MvPolynomial.homogeneousComponent_isHomogeneous n p)

theorem physicalSphere_eq_zero_of_harmonic_polynomial_moments
    (f : C(PhysicalUnitSphere, ℂ))
    (hf : ∀ (p : PhysicalRealPolynomial) (n : ℕ), p.IsHomogeneous n →
      physicalPolynomialLaplacian p = 0 →
      (∫ z, (physicalSpherePolynomial p z : ℂ) * f z ∂physicalSphereMeasure) = 0) : f = 0 := by
  have hspan : physicalHarmonicPolynomialSpan ≤ (physicalSphereMoment f).ker := by
    apply Submodule.span_le.mpr
    rintro g ⟨p, n, hp, hDp, rfl⟩
    exact hf p n hp hDp
  apply physicalSphere_eq_zero_of_polynomial_moments
  intro p
  exact hspan (physicalSpherePolynomial_mem_harmonic_span p)

theorem physicalSphere_exists_harmonic_polynomial_moment
    (f : C(PhysicalUnitSphere, ℂ)) (hf : f ≠ 0) :
    ∃ (p : PhysicalRealPolynomial) (n : ℕ), p.IsHomogeneous n ∧
      physicalPolynomialLaplacian p = 0 ∧
      (∫ z, (physicalSpherePolynomial p z : ℂ) * f z ∂physicalSphereMeasure) ≠ 0 := by
  by_contra! h
  exact hf (physicalSphere_eq_zero_of_harmonic_polynomial_moments f h)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialHarmonic
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Degree-zero extensions of homogeneous harmonic polynomials

The ambient Laplacian of the extension is the spherical eigenvalue
`-ell * (ell + 10) / r²`. This supplies actual angular tests rather than an
assumed complete family of spherical harmonics.
-/

open Set MvPolynomial
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem physicalRadiusPower_neg_nat_half (ell : ℕ) (x : E) :
    physicalRadiusPower (-(ell : ℝ) / 2) x = ((‖x‖ : ℂ) ^ ell)⁻¹ := by
  have he : (2 : ℝ) * (-(ell : ℝ) / 2) = -(ell : ℝ) := by ring
  unfold physicalRadiusPower
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  norm_num only [Nat.cast_ofNat]
  rw [he, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]

theorem physicalHarmonicExtension_eq_div (p : PhysicalRealPolynomial) (ell : ℕ) (x : E) :
    physicalHarmonicExtension p ell x =
      physicalPolynomialFunction p x / (‖x‖ : ℂ) ^ ell := by
  rw [physicalHarmonicExtension, physicalRadiusPower_neg_nat_half]
  ring

theorem physicalHarmonicExtension_ray (p : PhysicalRealPolynomial) (ell : ℕ)
    (hp : p.IsHomogeneous ell) (x : E) (t : ℝ) (ht : 0 < t) :
    physicalHarmonicExtension p ell (t • x) = physicalHarmonicExtension p ell x := by
  rw [physicalHarmonicExtension_eq_div, physicalHarmonicExtension_eq_div,
    physicalPolynomialFunction_smul p ell hp, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    Complex.ofReal_mul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero ell (Complex.ofReal_ne_zero.mpr ht.ne'))

theorem physicalHarmonicExtension_sphere (p : PhysicalRealPolynomial) (ell : ℕ)
    (z : PhysicalUnitSphere) :
    physicalHarmonicExtension p ell z.1 = (physicalSpherePolynomial p z : ℂ) := by
  have hz : ‖z.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [physicalHarmonicExtension_eq_div, hz, Complex.ofReal_one, one_pow, div_one,
    physicalPolynomialFunction_eval, physicalSpherePolynomial_apply]

theorem physicalHarmonicExtension_laplacian (p : PhysicalRealPolynomial) (ell : ℕ)
    (hp : p.IsHomogeneous ell) (hDp : physicalPolynomialLaplacian p = 0)
    (x : E) (hx : x ≠ 0) :
    Δ (physicalHarmonicExtension p ell) x =
      -(((ell : ℂ) * (ell + 10)) / (‖x‖ ^ 2 : ℝ)) * physicalHarmonicExtension p ell x := by
  let c : ℝ := -(ell : ℝ) / 2
  have hs : ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hP : ContDiffAt ℝ 2 (physicalPolynomialFunction p) x :=
    ((physicalPolynomialFunction_contDiff p).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt
  have hR : ContDiffAt ℝ 2 (physicalRadiusPower c) x :=
    (physicalRadiusPower_contDiffAt c x hx).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hsum : (∑ i : Fin 12,
      fderiv ℝ (physicalRadiusPower c) x (EuclideanSpace.basisFun (Fin 12) ℝ i) *
        fderiv ℝ (physicalPolynomialFunction p) x (EuclideanSpace.basisFun (Fin 12) ℝ i)) =
      (2 * (c : ℂ) / (‖x‖ ^ 2 : ℝ) * physicalRadiusPower c x) *
        fderiv ℝ (physicalPolynomialFunction p) x x := by
    rw [← radial_basis_derivative_contraction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [physicalRadiusPower_fderiv c x _ hx]
    ring
  change Δ (fun y => physicalRadiusPower c y * physicalPolynomialFunction p y) x = _
  rw [laplacian_complex_mul_at _ _ x hR hP, physicalPolynomialFunction_laplacian, hDp,
    map_zero, Pi.zero_apply, mul_zero, zero_add, physicalRadiusPower_laplacian c x hx,
    hsum, physicalPolynomialFunction_euler p ell hp]
  dsimp only [physicalHarmonicExtension, c]
  push_cast
  field_simp [hs]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicCompleteness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A nonzero physical function has a nonzero spherical harmonic coefficient

Polynomial density and harmonic decomposition give the exact completeness
consequence needed for the finite-dimensional spectral classification.
-/

open Set MeasureTheory
open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_exists_nonzero_away_origin (F : E → ℂ) (hF : Continuous F)
    (hne : F ≠ 0) : ∃ x : E, x ≠ 0 ∧ F x ≠ 0 := by
  by_contra! h
  apply hne
  exact Continuous.ext_on (dense_compl_singleton (0 : E)) hF continuous_const
    (fun x hx => h x (by simpa only [mem_compl_iff, mem_singleton_iff] using hx))

theorem physical_exists_nonzero_harmonic_coefficient (F : E → ℂ)
    (hF : Continuous F) (hne : F ≠ 0) :
    ∃ (p : PhysicalRealPolynomial) (ell : ℕ) (r : ℝ),
      p.IsHomogeneous ell ∧ physicalPolynomialLaplacian p = 0 ∧ 0 < r ∧
      harmonicAngularCoefficient (physicalHarmonicExtension p ell) F r ≠ 0 := by
  obtain ⟨x, hx, hFx⟩ := continuous_exists_nonzero_away_origin F hF hne
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let f : C(PhysicalUnitSphere, ℂ) :=
    ⟨fun z => F (r • z.1), by fun_prop⟩
  have hf : f ≠ 0 := by
    intro hf
    let z : PhysicalUnitSphere := ⟨r⁻¹ • x, by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hr, r, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    have hz := DFunLike.congr_fun hf z
    apply hFx
    simpa only [f, z, ContinuousMap.coe_mk, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      ContinuousMap.zero_apply] using hz
  obtain ⟨p, ell, hp, hDp, hm⟩ := physicalSphere_exists_harmonic_polynomial_moment f hf
  refine ⟨p, ell, r, hp, hDp, hr, ?_⟩
  simpa only [harmonicAngularCoefficient, physicalHarmonicExtension_sphere, f,
    ContinuousMap.coe_mk] using hm

theorem physical_exists_spherical_eigenfunction (F : E → ℂ)
    (hF : Continuous F) (hne : F ≠ 0) :
    ∃ (ell : ℕ) (Y : E → ℂ) (r : ℝ),
      (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) ∧
      (∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x) ∧
      (∀ x : E, x ≠ 0 → Δ Y x =
        -(((ell : ℂ) * (ell + 10)) / (‖x‖ ^ 2 : ℝ)) * Y x) ∧
      0 < r ∧ harmonicAngularCoefficient Y F r ≠ 0 := by
  obtain ⟨p, ell, r, hp, hDp, hr, hm⟩ :=
    physical_exists_nonzero_harmonic_coefficient F hF hne
  exact ⟨ell, physicalHarmonicExtension p ell, r,
    physicalHarmonicExtension_contDiffAt p ell, physicalHarmonicExtension_ray p ell hp,
    physicalHarmonicExtension_laplacian p ell hp hDp, hr, hm⟩

theorem physical_pair_exists_spherical_eigenfunction (F G : E → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (hne : ∃ x : E, F x ≠ 0 ∨ G x ≠ 0) :
    ∃ (ell : ℕ) (Y : E → ℂ) (r : ℝ),
      (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) ∧
      (∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x) ∧
      (∀ x : E, x ≠ 0 → Δ Y x =
        -(((ell : ℂ) * (ell + 10)) / (‖x‖ ^ 2 : ℝ)) * Y x) ∧
      0 < r ∧ (harmonicAngularCoefficient Y F r ≠ 0 ∨
        harmonicAngularCoefficient Y G r ≠ 0) := by
  obtain ⟨x, hx⟩ := hne
  rcases hx with hx | hx
  · have hF0 : F ≠ 0 := fun h => hx (congrFun h x)
    obtain ⟨ell, Y, r, hYs, hYr, hYe, hr, hm⟩ :=
      physical_exists_spherical_eigenfunction F hF hF0
    exact ⟨ell, Y, r, hYs, hYr, hYe, hr, Or.inl hm⟩
  · have hG0 : G ≠ 0 := fun h => hx (congrFun h x)
    obtain ⟨ell, Y, r, hYs, hYr, hYe, hr, hm⟩ :=
      physical_exists_spherical_eigenfunction G hG hG0
    exact ⟨ell, Y, r, hYs, hYr, hYe, hr, Or.inr hm⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicFunctional
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear harmonic observations and their separating property -/

open Set MeasureTheory

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem physical_zero_of_harmonic_coefficients (F : E → ℂ) (hF : Continuous F)
    (h : ∀ (p : PhysicalRealPolynomial) (ell : ℕ), p.IsHomogeneous ell →
      physicalPolynomialLaplacian p = 0 → ∀ r : ℝ, 0 < r →
        harmonicAngularCoefficient (physicalHarmonicExtension p ell) F r = 0) : F = 0 := by
  by_contra hne
  obtain ⟨p, ell, r, hp, hDp, hr, hm⟩ := physical_exists_nonzero_harmonic_coefficient F hF hne
  exact hm (h p ell hp hDp r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicBounded
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniformly bounded radial channels from the actual C₀ realization

A smooth angular test is bounded on the unit sphere. Thus the radial
channel of a C₀ physical function is uniformly bounded at every radius.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem harmonicAngularCoefficient_bounded (Y : E → ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) (F : C₀(E, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ‖harmonicAngularCoefficient Y F r‖ ≤ M := by
  have hYs : Continuous (fun z : PhysicalUnitSphere => Y z.1) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hn : ‖z.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using z.2
    have hz : z.1 ≠ 0 := by
      intro h
      simp [h] at hn
    exact ((hY z.1 hz).continuousAt).comp continuous_subtype_val.continuousAt
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hYs.continuousOn
  refine ⟨(max K 0 * ‖F‖) * physicalSphereMeasure.real univ, by positivity, ?_⟩
  intro r
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with z
  rw [norm_mul]
  exact mul_le_mul ((hK z (mem_univ _)).trans (le_max_left K 0))
    ((BoundedContinuousFunction.norm_coe_le_norm F.toBCF _).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm)
    (norm_nonneg _) (le_max_right K 0)

theorem homogeneous_harmonic_channel_bounded (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k)
    (Y : E → ℂ) (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ,
      ‖harmonicAngularCoefficient Y (homogeneousPhysicalCLM a k ha ha1 hk u) r‖ ≤ M :=
  harmonicAngularCoefficient_bounded Y hY (homogeneousPhysicalCLM a k ha ha1 hk u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialSchwartz
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.schwartzRadialRestriction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Radial Schwartz derivatives are Cartesian tensor contractions

This is the dense-domain identity for the completed radial derivative.
-/

open MeasureTheory Set LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- The ordinary radial derivative is the contraction of the Cartesian jet
against the unit vector, with no lower-order correction terms. -/
theorem schwartz_radial_iteratedDeriv (N : ℕ) (f : 𝓢(E, ℂ))
    (ω : PhysicalUnitSphere) (r : ℝ) :
    iteratedDeriv N (fun t : ℝ => f (t • ω.1)) r =
      ∑ j : Fin N → Fin 12,
        (radialTensorCoefficient N j ω : ℂ) *
          homogeneousOrderedDerivative N j f (r • ω.1) := by
  have hw : ‖ω.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.2
  let L : ℝ →L[ℝ] E := (LinearIsometry.toSpanSingleton ℝ E hw).toContinuousLinearMap
  have hL := L.iteratedFDeriv_comp_right (f.smooth ⊤) r (i := N) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hjet : iteratedDeriv N (fun t : ℝ => f (t • ω.1)) r =
      iteratedFDeriv ℝ N f (r • ω.1) (fun _ => ω.1) := by
    change iteratedFDeriv ℝ N (f ∘ L) r (fun _ => (1 : ℝ)) = _
    rw [hL]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      L, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.toSpanSingleton_apply,
      one_smul]
  rw [hjet]
  have hb : (∑ j : Fin 12, ω.1 j • (EuclideanSpace.basisFun (Fin 12) ℝ) j) = ω.1 := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 12) ℝ).sum_repr ω.1
  calc
    _ = iteratedFDeriv ℝ N f (r • ω.1)
        (fun _ : Fin N => ∑ j : Fin 12, ω.1 j • (EuclideanSpace.basisFun (Fin 12) ℝ) j) := by
      rw [hb]
    _ = ∑ j : Fin N → Fin 12, (∏ i, ω.1 (j i)) •
        iteratedFDeriv ℝ N f (r • ω.1)
          (fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i)) := by
      rw [ContinuousMultilinearMap.map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact ContinuousMultilinearMap.map_smul_univ _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      rfl


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialComplexTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.physicalPolarTest_apply _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex radial integration by parts on the Schwartz core -/

open MeasureTheory Set LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- The complex bilinear form of radial integration by parts. -/
theorem schwartz_radial_integral_mul_by_parts (N : ℕ) (ψ : 𝓢(ℝ, ℂ))
    (f : 𝓢(E, ℂ)) (ω : PhysicalUnitSphere) :
    (∫ r : ℝ, ψ r *
      (∑ j : Fin N → Fin 12, (radialTensorCoefficient N j ω : ℂ) *
        homogeneousOrderedDerivative N j f (r • ω.1))) =
      (-1 : ℂ) ^ N * ∫ r : ℝ,
        ((∂^{fun _ : Fin N => (1 : ℝ)} ψ) r) * f (r • ω.1) := by
  have hibp (M : ℕ) (v : Fin M → ℝ) (φ g : 𝓢(ℝ, ℂ)) :
      (∫ r : ℝ, φ r * ((∂^{v} g) r)) =
        (-1 : ℂ) ^ M * ∫ r : ℝ, ((∂^{fun i => v (Fin.rev i)} φ) r) * g r := by
    induction M generalizing φ g with
    | zero => simp
    | succ M ih =>
        rw [iteratedLineDerivOp_succ_left]
        have h := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
          (μ := (volume : Measure ℝ)) φ (∂^{Fin.tail v} g)
          (ContinuousLinearMap.mul ℝ ℂ) (v 0)
        change (∫ r : ℝ, φ r * ((∂_{v 0} (∂^{Fin.tail v} g)) r)) =
          -(∫ r : ℝ, ((∂_{v 0} φ) r) * ((∂^{Fin.tail v} g) r)) at h
        rw [h, ih (Fin.tail v) (∂_{v 0} φ) g]
        have ht : (∂^{fun i => v (Fin.rev i)} φ) =
            ∂^{fun i => Fin.tail v (Fin.rev i)} (∂_{v 0} φ) := by
          rw [iteratedLineDerivOp_succ_right]
          simp only [Fin.rev_last]
          congr 1
          funext i
          simp only [Fin.init_def, Fin.tail_def, Fin.rev_castSucc]
        rw [ht, pow_succ]
        ring
  have h := hibp N (fun _ : Fin N => (1 : ℝ)) ψ (schwartzRadialRestriction ω f)
  have hj (r : ℝ) : (∂^{fun _ : Fin N => (1 : ℝ)}
      (schwartzRadialRestriction ω f)) r =
      ∑ j : Fin N → Fin 12, (radialTensorCoefficient N j ω : ℂ) *
        homogeneousOrderedDerivative N j f (r • ω.1) := by
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change iteratedDeriv N (fun t : ℝ => f (t • ω.1)) r = _
    exact schwartz_radial_iteratedDeriv N f ω r
  simpa only [hj, schwartzRadialRestriction_apply] using h


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalRadialTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local radial integration by parts with a smooth test

Only derivatives on the support of the test are used. This is the local
classical side of the distributional identification; exterior solutions
need no artificial extension through the origin.
-/

open MeasureTheory Set
open scoped SchwartzMap

namespace DefocusingNLS

private theorem integrable_compactTest_mul (ψ : 𝓢(ℝ, ℂ))
    (hψ : HasCompactSupport ψ) (F : ℝ → ℂ)
    (hF : ∀ r ∈ tsupport ψ, ContinuousAt F r) :
    Integrable (fun r => ψ r * F r) := by
  have hc : Continuous (fun r => ψ r * F r) := by
    apply continuous_of_tsupport
    intro r hr
    exact ψ.continuous.continuousAt.mul (hF r (tsupport_mul_subset_left hr))
  exact hc.integrable_of_hasCompactSupport hψ.mul_right

/-- Classical local jets satisfy the full transposed identity against each
smooth compactly supported test in their domain. -/
theorem local_radial_iterated_integration_by_parts (U : Set ℝ)
    (F : ℕ → ℝ → ℂ)
    (hF : ∀ j r, r ∈ U → HasDerivAt (F j) (F (j + 1) r) r)
    (N : ℕ) (ψ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ r : ℝ, ψ r * F N r) =
      (-1 : ℂ) ^ N * ∫ r : ℝ, scalarSchwartzJet N ψ r * F 0 r := by
  induction N generalizing ψ with
  | zero => simp [scalarSchwartzJet]
  | succ N ih =>
      let ψ' := SchwartzMap.derivCLM ℂ ℂ ψ
      have hs' : tsupport ψ' ⊆ tsupport ψ := SchwartzMap.tsupport_derivCLM_subset ℂ ψ
      have hc' : HasCompactSupport ψ' := hc.of_isClosed_subset isClosed_closure hs'
      have hfirst : (∫ r : ℝ, ψ r * F (N + 1) r) =
          -(∫ r : ℝ, ψ' r * F N r) := by
        apply integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
          (L := ContinuousLinearMap.mul ℝ ℂ)
        · intro r _
          exact ψ.hasDerivAt r
        · intro r hr
          exact hF N r (hs hr)
        · exact integrable_compactTest_mul ψ hc (F (N + 1))
            (fun r hr => (hF (N + 1) r (hs hr)).continuousAt)
        · exact integrable_compactTest_mul ψ' hc' (F N)
            (fun r hr => (hF N r (hs (hs' hr))).continuousAt)
        · exact integrable_compactTest_mul ψ hc (F N)
            (fun r hr => (hF N r (hs hr)).continuousAt)
      rw [hfirst, ih ψ' hc' (hs'.trans hs)]
      have hj : scalarSchwartzJet N ψ' = scalarSchwartzJet (N + 1) ψ := by
        exact (Function.iterate_succ_apply (SchwartzMap.derivCLM ℂ ℂ) N ψ).symm
      rw [hj, pow_succ]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialCompletion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local integrability of the completed radial derivative

The extension by zero is only a measurable representative. On positive radii
its weighted square integral is exactly the polar L² integral.
-/

open MeasureTheory Set Filter

namespace DefocusingNLS

theorem positiveRadiusExtension_aestronglyMeasurable
    (g : PhysicalPositiveRadius → ℂ) (hg : MemLp g 2 physicalRadiusMeasure) :
    AEStronglyMeasurable (positiveRadiusExtension g) (volume.restrict (Ioi 0)) := by
  have hμ : volume.comap (Subtype.val : PhysicalPositiveRadius → ℝ) ≪
      physicalRadiusMeasure := by
    apply withDensity_absolutelyContinuous'
    · exact (show Measurable (fun r : PhysicalPositiveRadius =>
        ENNReal.ofReal (r.1 ^ (11 : ℕ))) by fun_prop).aemeasurable
    · exact Eventually.of_forall (fun r =>
        (ENNReal.ofReal_pos.mpr (pow_pos r.2 11)).ne')
  have hm := hg.aestronglyMeasurable.mono_ac hμ
  rw [← map_comap_subtype_coe measurableSet_Ioi,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).aestronglyMeasurable_map_iff]
  simpa only [Function.comp_def, positiveRadiusExtension_coe] using hm

theorem positiveRadiusExtension_weighted_square
    (g : PhysicalPositiveRadius → ℂ) (hg : MemLp g 2 physicalRadiusMeasure) :
    IntegrableOn (fun r : ℝ => r ^ (11 : ℕ) * ‖positiveRadiusExtension g r‖ ^ 2)
      (Ioi 0) := by
  apply radial_weighted_integrable_of_memLp
  simpa only [positiveRadiusExtension_coe] using hg

/-- The Jacobian times the completed radial derivative is locally integrable
on the entire positive half-line. -/
theorem positiveRadiusExtension_weighted_locallyIntegrable
    (g : PhysicalPositiveRadius → ℂ) (hg : MemLp g 2 physicalRadiusMeasure) :
    LocallyIntegrableOn (fun r : ℝ => (r : ℂ) ^ (11 : ℕ) * positiveRadiusExtension g r)
      (Ioi 0) := by
  have hm := positiveRadiusExtension_aestronglyMeasurable g hg
  have hsq := positiveRadiusExtension_weighted_square g hg
  intro x hx
  change 0 < x at hx
  have hlo : 0 < x / 2 := by linarith [hx]
  have hlx : x / 2 < x := by linarith [hx]
  have hxu : x < x + 1 := by linarith
  have hs : Icc (x / 2) (x + 1) ⊆ Ioi (0 : ℝ) :=
    fun r hr => lt_of_lt_of_le hlo hr.1
  refine ⟨Icc (x / 2) (x + 1),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hlx hxu), ?_⟩
  have hi : IntegrableOn (fun r : ℝ => r ^ (11 : ℕ) +
      r ^ (11 : ℕ) * ‖positiveRadiusExtension g r‖ ^ 2)
      (Icc (x / 2) (x + 1)) :=
    (continuous_id.pow 11).continuousOn.integrableOn_Icc.add (hsq.mono_set hs)
  apply hi.mono'
    (((Complex.continuous_ofReal.pow 11).aestronglyMeasurable).mul
      (hm.mono_measure (Measure.restrict_mono hs le_rfl)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hr0 : 0 ≤ r := (hs hr).le
  have hnorm : ‖positiveRadiusExtension g r‖ ≤ 1 + ‖positiveRadiusExtension g r‖ ^ 2 := by
    nlinarith [sq_nonneg (‖positiveRadiusExtension g r‖ - 1)]
  change ‖(r : ℂ) ^ (11 : ℕ) * positiveRadiusExtension g r‖ ≤ _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  nlinarith [mul_le_mul_of_nonneg_left hnorm (pow_nonneg hr0 11)]

/-- Once a classical representative agrees almost everywhere on a tail, it
inherits the exact radial weighted L² condition. -/
theorem positiveRadiusExtension_weighted_square_tail
    (g : PhysicalPositiveRadius → ℂ) (hg : MemLp g 2 physicalRadiusMeasure)
    (R : ℝ) (hR : 0 ≤ R) (F : ℝ → ℂ)
    (heq : ∀ᵐ r ∂volume, r ∈ Ioi R → positiveRadiusExtension g r = F r) :
    IntegrableOn (fun r : ℝ => r ^ (11 : ℕ) * ‖F r‖ ^ 2) (Ioi R) := by
  apply ((positiveRadiusExtension_weighted_square g hg).mono_set
    (Ioi_subset_Ioi hR)).congr
  filter_upwards [heq.filter_mono ae_restrict_le,
    ae_restrict_mem measurableSet_Ioi] with r hr hmem
  rw [hr hmem]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolarTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrable polar tests of the faithful physical realization

The radial variable here is ordinary Lebesgue measure on the real line.
This lets a compactly supported radial test absorb the polar Jacobian before
integration by parts. The test is a bounded functional on physical C0.
-/

open MeasureTheory Set
open scoped ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- The product-test functional equals its iterated angular/radial formula. -/
theorem physicalPolarTest_product (h : PhysicalUnitSphere → ℂ) (φ : ℝ → ℂ)
    (hh : Integrable h physicalSphereMeasure) (hφ : Integrable φ)
    (f : C₀(E, ℂ)) :
    physicalPolarTest (fun p => star (h p.1) * φ p.2)
        (integrable_linePolarProduct h φ hh hφ) f =
      ∫ ω, star (h ω) * (∫ r, φ r * f (r • ω.1)) ∂physicalSphereMeasure := by
  rw [physicalPolarTest_apply]
  change (∫ p, star (h p.1) * φ p.2 * f (p.2 • p.1.1)
    ∂physicalSphereMeasure.prod volume) = _
  trans ∫ ω, ∫ r, star (h ω) * φ r * f (r • ω.1) ∂volume ∂physicalSphereMeasure
  · exact integral_prod _ (integrable_linePolarTest _ (integrable_linePolarProduct h φ hh hφ) f)
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [mul_assoc, integral_const_mul]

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

/-- On the dense Schwartz domain the polar completion agrees with the
ordinary Cartesian derivative pulled back along the polar map. -/
theorem homogeneousPolarDerivative_Schwartz_ae (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (j : Fin N → Fin 12) (f : SchwartzMap (EuclideanSpace ℝ (Fin 12)) ℂ) :
    homogeneousPolarDerivative a N ha ha1 hk j
        (homogeneousSchwartzEmbedding a N ha ha1 hk f) =ᵐ[physicalPolarMeasure]
      fun p => homogeneousOrderedDerivative N j f (p.2.1 • p.1.1) := by
  change physicalPolarL2 (homogeneousPhysicalDerivative a N ha ha1 hk j
    (homogeneousSchwartzEmbedding a N ha ha1 hk f)) =ᵐ[physicalPolarMeasure] _
  rw [homogeneousPhysicalDerivative_Schwartz]
  have h := physicalPolarL2_ae (homogeneousOrderedDerivativeL2 N j f)
  have hc := measurePreserving_physicalPolarPoint.quasiMeasurePreserving.ae_eq_comp
    (SchwartzMap.coeFn_toLp (homogeneousOrderedDerivative N j f) 2 volume)
  exact h.trans hc

private theorem integrable_polarTestPair (h : PhysicalUnitSphere → ℂ)
    (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure)
    (F : Lp ℂ 2 physicalPolarMeasure) :
    Integrable (fun p : PhysicalUnitSphere × PhysicalPositiveRadius =>
      inner ℂ (h p.1 * star (ψ p.2)) (F p)) physicalPolarMeasure := by
  apply (L2.integrable_inner (𝕜 := ℂ) (polarProductTest h ψ hh hψ) F).congr
  filter_upwards [(memLp_polarProductTest h ψ hh hψ).coeFn_toLp] with p hp
  change polarProductTest h ψ hh hψ p = _ at hp
  rw [hp]

private theorem inner_polarTest (c ψ z : ℂ) :
    inner ℂ (c * star ψ) z = ψ * inner ℂ c z := by
  simp only [RCLike.inner_apply']
  change star (c * star ψ) * z = ψ * (star c * z)
  rw [star_mul, star_star]
  ring

/-- The test functional is exactly the radial integral of its angular projection. -/
theorem polarProductTest_pairing (h : PhysicalUnitSphere → ℂ)
    (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure)
    (F : Lp ℂ 2 physicalPolarMeasure) :
    inner ℂ (polarProductTest h ψ hh hψ) F =
      ∫ r, ψ r * (∫ ω, inner ℂ (h ω) (F (ω, r)) ∂physicalSphereMeasure)
        ∂physicalRadiusMeasure := by
  rw [L2.inner_def]
  have he : (∫ p, inner ℂ (polarProductTest h ψ hh hψ p) (F p)
      ∂physicalPolarMeasure) =
      ∫ p : PhysicalUnitSphere × PhysicalPositiveRadius,
        inner ℂ (h p.1 * star (ψ p.2)) (F p) ∂physicalPolarMeasure := by
    apply integral_congr_ae
    filter_upwards [(memLp_polarProductTest h ψ hh hψ).coeFn_toLp] with p hp
    change polarProductTest h ψ hh hψ p = _ at hp
    rw [hp]
  rw [he]
  change (∫ p : PhysicalUnitSphere × PhysicalPositiveRadius,
    inner ℂ (h p.1 * star (ψ p.2)) (F p)
      ∂physicalSphereMeasure.prod physicalRadiusMeasure) = _
  rw [integral_prod_symm _ (integrable_polarTestPair h ψ hh hψ F)]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [inner_polarTest, integral_const_mul]

/-- The bounded completion-level functional has the expected integral formula. -/
theorem homogeneousRadialTest_apply (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure)
    (u : HomogeneousY a N) :
    homogeneousRadialTest a N ha ha1 hk h ψ hh hψ u =
      ∫ r, ψ r * homogeneousRadialAngularDerivative a N ha ha1 hk h u r
        ∂physicalRadiusMeasure := by
  classical
  have hi (j : Fin N → Fin 12) :
      Integrable (fun r => ψ r * (∫ ω,
        inner ℂ ((radialTensorCoefficient N j ω : ℂ) * h ω)
          (homogeneousPolarDerivative a N ha ha1 hk j u (ω, r))
          ∂physicalSphereMeasure)) physicalRadiusMeasure := by
    have hpair := (integrable_polarTestPair
      (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω) ψ
      (memLp_radialTensor_test N j h hh) hψ
      (homogeneousPolarDerivative a N ha ha1 hk j u)).integral_prod_right
    simpa only [inner_polarTest, integral_const_mul] using hpair
  simp only [homogeneousRadialTest, sum_apply,
    homogeneousRadialTestComponent, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    polarProductTest_pairing, homogeneousRadialAngularDerivative, Finset.mul_sum]
  exact (integral_finsetSum _ (fun j _ => hi j)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialWeakTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.positiveRadiusExtension_coe _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact radial weak derivatives of the completed homogeneous space

The identity is proved on Schwartz functions by radial integration by parts,
then extended through the faithful Y completion using two bounded functionals.
No classical high derivative of the completed vector is assumed.
-/

open MeasureTheory Set
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem radial_tensor_inner (t : ℝ) (h ψ z : ℂ) :
    inner ℂ ((t : ℂ) * h * star ψ) z = ψ * star h * ((t : ℂ) * z) := by
  rw [RCLike.inner_apply']
  change star ((t : ℂ) * h * star ψ) * z = _
  rw [star_mul, star_mul, star_star]
  have ht : star (t : ℂ) = (t : ℂ) := by simp
  rw [ht]
  ring

/-- Dense-domain version of the exact transposed radial identity. -/
theorem homogeneousRadialTest_Schwartz (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ r, r ≤ 0 → ψ r = 0) (f : 𝓢(E, ℂ)) :
    homogeneousRadialTest a N ha ha1 hk h (fun r => ψ r) hh (memLp_radialSchwartz ψ)
        (homogeneousSchwartzEmbedding a N ha ha1 hk f) =
      (-1 : ℂ) ^ N * physicalPolarTest
        (fun p => star (h p.1) * radialTransposedTest N ψ p.2)
        (integrable_linePolarProduct h (radialTransposedTest N ψ)
          (hh.integrable (by norm_num)) (radialTransposedTest N ψ).integrable)
        (homogeneousPhysicalCLM a N ha ha1 hk
          (homogeneousSchwartzEmbedding a N ha ha1 hk f)) := by
  classical
  let u := homogeneousSchwartzEmbedding a N ha ha1 hk f
  let D (j : Fin N → Fin 12) (p : PhysicalUnitSphere × PhysicalPositiveRadius) : ℂ :=
    inner ℂ ((radialTensorCoefficient N j p.1 : ℂ) * h p.1 * star (ψ p.2.1))
      (homogeneousOrderedDerivative N j f (p.2.1 • p.1.1))
  have hi (j : Fin N → Fin 12) : Integrable (D j) physicalPolarMeasure := by
    let W := polarProductTest (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω)
      (fun r => ψ r) (memLp_radialTensor_test N j h hh) (memLp_radialSchwartz ψ)
    let T := homogeneousPolarDerivative a N ha ha1 hk j u
    apply (L2.integrable_inner (𝕜 := ℂ) W T).congr
    filter_upwards [(memLp_polarProductTest
      (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω) (fun r => ψ r)
      (memLp_radialTensor_test N j h hh) (memLp_radialSchwartz ψ)).coeFn_toLp,
      homogeneousPolarDerivative_Schwartz_ae a N ha ha1 hk j f] with p hW hT
    change W p = _ at hW
    change T p = _ at hT
    change inner ℂ (W p) (T p) = D j p
    rw [hW, hT]
  have he (j : Fin N → Fin 12) :
      homogeneousRadialTestComponent a N ha ha1 hk j h (fun r => ψ r) hh
        (memLp_radialSchwartz ψ) u = ∫ p, D j p ∂physicalPolarMeasure := by
    change inner ℂ
      (polarProductTest (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω)
        (fun r => ψ r) (memLp_radialTensor_test N j h hh) (memLp_radialSchwartz ψ))
      (homogeneousPolarDerivative a N ha ha1 hk j u) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_polarProductTest
      (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω) (fun r => ψ r)
      (memLp_radialTensor_test N j h hh) (memLp_radialSchwartz ψ)).coeFn_toLp,
      homogeneousPolarDerivative_Schwartz_ae a N ha ha1 hk j f] with p hW hT
    change polarProductTest (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω)
      (fun r => ψ r) (memLp_radialTensor_test N j h hh)
      (memLp_radialSchwartz ψ) p = _ at hW
    change homogeneousPolarDerivative a N ha ha1 hk j u p = _ at hT
    rw [hW, hT]
  have hsum : Integrable (fun p => ∑ j : Fin N → Fin 12, D j p) physicalPolarMeasure :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hpoint (ω : PhysicalUnitSphere) :
      (∫ r : PhysicalPositiveRadius, ∑ j : Fin N → Fin 12, D j (ω, r)
        ∂physicalRadiusMeasure) =
        (-1 : ℂ) ^ N * star (h ω) *
          ∫ r : ℝ, radialTransposedTest N ψ r * f (r • ω.1) := by
    let S : ℝ → ℂ := fun r => ∑ j : Fin N → Fin 12,
      (radialTensorCoefficient N j ω : ℂ) * homogeneousOrderedDerivative N j f (r • ω.1)
    have hd (r : PhysicalPositiveRadius) :
        (∑ j : Fin N → Fin 12, D j (ω, r)) = ψ r * star (h ω) * S r := by
      simp only [D, radial_tensor_inner, S, Finset.mul_sum]
    simp_rw [hd]
    rw [integral_physicalRadiusMeasure (fun r => ψ r * star (h ω) * S r)]
    calc
      (∫ r in Ioi (0 : ℝ), r ^ (11 : ℕ) • (ψ r * star (h ω) * S r)) =
          ∫ r in Ioi (0 : ℝ), star (h ω) * (radialWeightedSchwartzTest ψ r * S r) := by
        apply integral_congr_ae
        filter_upwards [] with r
        simp only [radialWeightedSchwartzTest_apply, Complex.real_smul, Complex.ofReal_pow]
        ring
      _ = ∫ r : ℝ, star (h ω) * (radialWeightedSchwartzTest ψ r * S r) :=
        integral_Ioi_eq_of_zero_nonpositive _ (fun r hr => by simp [hψ r hr])
      _ = star (h ω) * ((-1 : ℂ) ^ N *
          ∫ r : ℝ, radialTransposedTest N ψ r * f (r • ω.1)) := by
        rw [integral_const_mul]
        change star (h ω) * (∫ r : ℝ, radialWeightedSchwartzTest ψ r *
          (∑ j : Fin N → Fin 12, (radialTensorCoefficient N j ω : ℂ) *
            homogeneousOrderedDerivative N j f (r • ω.1))) = _
        rw [schwartz_radial_integral_mul_by_parts]
        rfl
      _ = _ := by ring
  calc
    homogeneousRadialTest a N ha ha1 hk h (fun r => ψ r) hh
        (memLp_radialSchwartz ψ) u =
        ∑ j : Fin N → Fin 12, ∫ p, D j p ∂physicalPolarMeasure := by
      simp only [homogeneousRadialTest, sum_apply, he]
    _ = ∫ p, ∑ j : Fin N → Fin 12, D j p ∂physicalPolarMeasure :=
      (integral_finsetSum _ (fun j _ => hi j)).symm
    _ = ∫ ω, ∫ r, ∑ j : Fin N → Fin 12, D j (ω, r)
        ∂physicalRadiusMeasure ∂physicalSphereMeasure := integral_prod _ hsum
    _ = (-1 : ℂ) ^ N * ∫ ω, star (h ω) *
        (∫ r : ℝ, radialTransposedTest N ψ r * f (r • ω.1))
        ∂physicalSphereMeasure := by
      simp_rw [hpoint, mul_assoc]
      rw [integral_const_mul]
    _ = _ := by
      rw [physicalPolarTest_product h (radialTransposedTest N ψ)
        (hh.integrable (by norm_num)) (radialTransposedTest N ψ).integrable]
      simp only [homogeneousPhysicalCLM_Schwartz]

/-- Exact weak radial differentiation for every vector in the completion. -/
theorem homogeneousRadial_weak_testing (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ r, r ≤ 0 → ψ r = 0) (u : HomogeneousY a N) :
    homogeneousRadialTest a N ha ha1 hk h (fun r => ψ r) hh (memLp_radialSchwartz ψ) u =
      (-1 : ℂ) ^ N * physicalPolarTest
        (fun p => star (h p.1) * radialTransposedTest N ψ p.2)
        (integrable_linePolarProduct h (radialTransposedTest N ψ)
          (hh.integrable (by norm_num)) (radialTransposedTest N ψ).integrable)
        (homogeneousPhysicalCLM a N ha ha1 hk u) := by
  let L := homogeneousRadialTest a N ha ha1 hk h (fun r => ψ r) hh (memLp_radialSchwartz ψ)
  let R : HomogeneousY a N →L[ℂ] ℂ := (-1 : ℂ) ^ N •
    (physicalPolarTest (fun p => star (h p.1) * radialTransposedTest N ψ p.2)
      (integrable_linePolarProduct h (radialTransposedTest N ψ)
        (hh.integrable (by norm_num)) (radialTransposedTest N ψ).integrable)).comp
      (homogeneousPhysicalCLM a N ha ha1 hk)
  have heq : L = R := by
    apply DFunLike.coe_injective
    apply (homogeneousSchwartzEmbedding_dense a N ha ha1 hk).equalizer L.continuous R.continuous
    funext f
    exact homogeneousRadialTest_Schwartz a N ha ha1 hk h hh ψ hψ f
  exact congrArg (fun T : HomogeneousY a N →L[ℂ] ℂ => T u) heq

/-- Integral form: the contracted L² derivative is the distributional Nth
radial derivative of the actual angular projection. -/
theorem homogeneousAngularProjection_weak_derivative (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ r, r ≤ 0 → ψ r = 0) (u : HomogeneousY a N) :
    (∫ r, ψ r * homogeneousRadialAngularDerivative a N ha ha1 hk h u r
      ∂physicalRadiusMeasure) =
      (-1 : ℂ) ^ N * ∫ r : ℝ, radialTransposedTest N ψ r *
        homogeneousAngularProjection a N ha ha1 hk h u r := by
  rw [← homogeneousRadialTest_apply a N ha ha1 hk h (fun r => ψ r) hh
    (memLp_radialSchwartz ψ) u, homogeneousRadial_weak_testing a N ha ha1 hk h hh ψ hψ u,
    physicalPolarTest_apply]
  congr 1
  let F := homogeneousPhysicalCLM a N ha ha1 hk u
  let K : PhysicalUnitSphere × ℝ → ℂ := fun p => star (h p.1) * radialTransposedTest N ψ p.2
  have hK : Integrable K physicalLinePolarMeasure :=
    integrable_linePolarProduct h (radialTransposedTest N ψ)
      (hh.integrable (by norm_num)) (radialTransposedTest N ψ).integrable
  have hint : Integrable (fun p : PhysicalUnitSphere × ℝ => K p * F (p.2 • p.1.1))
      physicalLinePolarMeasure := by
    apply (hK.norm.mul_const ‖F‖).mono'
      (hK.aestronglyMeasurable.mul
        (F.continuous.comp (continuous_snd.smul continuous_fst.subtype_val)).aestronglyMeasurable)
    filter_upwards [] with p
    change ‖K p * F (p.2 • p.1.1)‖ ≤ ‖K p‖ * ‖F‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (BoundedContinuousFunction.norm_coe_le_norm F.toBCF _).trans_eq
      ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
  change (∫ p, K p * F (p.2 • p.1.1) ∂physicalSphereMeasure.prod volume) = _
  rw [integral_prod_symm _ hint]
  apply integral_congr_ae
  filter_upwards [] with r
  change (∫ ω, (star (h ω) * radialTransposedTest N ψ r) * F (r • ω.1)
    ∂physicalSphereMeasure) =
    radialTransposedTest N ψ r *
      (∫ ω, inner ℂ (h ω) (F (r • ω.1)) ∂physicalSphereMeasure)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [RCLike.inner_apply']
  change (star (h ω) * radialTransposedTest N ψ r) * F (r • ω.1) =
    radialTransposedTest N ψ r * (star (h ω) * F (r • ω.1))
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.physicalSpherePolynomial_X _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Identification of the classical exterior radial derivative

Local smooth jets are identified with the completed radial L² derivative by
test functions. No smoothness through the origin or interface is required.
-/

open MeasureTheory Set Filter
open scoped SchwartzMap

namespace DefocusingNLS

private theorem compact_test_integrable (U : Set ℝ) (G : ℝ → ℂ)
    (hG : LocallyIntegrableOn G U) (ψ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun r => ψ r * G r) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_left _ _).trans (subset_tsupport ψ))).mp
  exact IntegrableOn.continuousOn_mul ψ.continuous.continuousOn
    (hG.integrableOn_compact_subset hs hc) hc

/-- Local test equality suffices to identify a classical representative of
the completed radial function on an exterior interval. -/
theorem positiveRadiusExtension_eq_of_local_testing
    (g : PhysicalPositiveRadius → ℂ) (hg : MemLp g 2 physicalRadiusMeasure)
    (R : ℝ) (hR : 0 ≤ R) (F : ℝ → ℂ) (hF : ContinuousOn F (Ioi R))
    (htest : ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ → tsupport ψ ⊆ Ioi R →
      (∫ r, ψ r * ((r : ℂ) ^ (11 : ℕ) * positiveRadiusExtension g r)) =
        ∫ r, ψ r * ((r : ℂ) ^ (11 : ℕ) * F r)) :
    ∀ᵐ r ∂volume, r ∈ Ioi R → positiveRadiusExtension g r = F r := by
  let G : ℝ → ℂ := fun r => (r : ℂ) ^ (11 : ℕ) * positiveRadiusExtension g r
  let H : ℝ → ℂ := fun r => (r : ℂ) ^ (11 : ℕ) * F r
  have hG : LocallyIntegrableOn G (Ioi R) :=
    (positiveRadiusExtension_weighted_locallyIntegrable g hg).mono_set (Ioi_subset_Ioi hR)
  have hH : LocallyIntegrableOn H (Ioi R) :=
    ((Complex.continuous_ofReal.pow 11).continuousOn.mul hF).locallyIntegrableOn
      measurableSet_Ioi
  have heq := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.sub hH)
    (by
      intro φ hφ hc hs
      have hcc : HasCompactSupport (fun r => (φ r : ℂ)) :=
        hc.comp_left (g := Complex.ofReal) (by simp)
      let ψ : 𝓢(ℝ, ℂ) := hcc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
      have hψ : HasCompactSupport ψ := hcc
      have hsψ : tsupport ψ ⊆ Ioi R := by
        change closure (Function.support (fun r => (φ r : ℂ))) ⊆ Ioi R
        have he : Function.support (fun r => (φ r : ℂ)) = Function.support φ := by
          ext r
          simp
        rwa [he]
      have hiG := compact_test_integrable (Ioi R) G hG ψ hψ hsψ
      have hiH := compact_test_integrable (Ioi R) H hH ψ hψ hsψ
      calc
        (∫ r, φ r • (G r - H r)) = ∫ r, ψ r * G r - ψ r * H r := by
          apply integral_congr_ae
          filter_upwards [] with r
          change φ r • (G r - H r) = (φ r : ℂ) * G r - (φ r : ℂ) * H r
          rw [Complex.real_smul, mul_sub]
        _ = (∫ r, ψ r * G r) - ∫ r, ψ r * H r := integral_sub hiG hiH
        _ = 0 := sub_eq_zero.mpr (htest ψ hψ hsψ))
  filter_upwards [heq] with r hr hmem
  have hr0 : 0 < r := hR.trans_lt hmem
  have hz : (r : ℂ) ^ (11 : ℕ) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
  have hh := sub_eq_zero.mp (hr hmem)
  exact (mul_left_cancel₀ hz hh)

private theorem radialTransposedTest_eq (N : ℕ) (ψ : 𝓢(ℝ, ℂ)) (r : ℝ) :
    radialTransposedTest N ψ r = scalarSchwartzJet N (radialWeightedSchwartzTest ψ) r := by
  rw [scalarSchwartzJet_apply]
  exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

/-- The classical Nth radial jet on a smooth exterior interval agrees almost
everywhere with the exact contraction of the completed Cartesian derivatives. -/
theorem homogeneousRadialAngularDerivative_eq_classical
    (a : ℝ) (N : ℕ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a N) (R : ℝ) (hR : 0 ≤ R) (F : ℕ → ℝ → ℂ)
    (hF : ∀ j r, r ∈ Ioi R → HasDerivAt (F j) (F (j + 1) r) r)
    (hF0 : F 0 = homogeneousAngularProjection a N ha ha1 hk h u) :
    ∀ᵐ r ∂volume, r ∈ Ioi R →
      positiveRadiusExtension (homogeneousRadialAngularDerivative a N ha ha1 hk h u) r =
        F N r := by
  apply positiveRadiusExtension_eq_of_local_testing _
    (homogeneousRadialAngularDerivative_memLp a N ha ha1 hk h hh u) R hR (F N)
    (fun r hr => (hF N r hr).continuousAt.continuousWithinAt)
  intro ψ hc hs
  have hψ : ∀ r, r ≤ 0 → ψ r = 0 := by
    intro r hr
    apply image_eq_zero_of_notMem_tsupport
    exact fun hm => (not_lt_of_ge (hr.trans hR)) (hs hm)
  have hweak := homogeneousAngularProjection_weak_derivative a N ha ha1 hk h hh ψ hψ u
  have hclass := local_radial_iterated_integration_by_parts (Ioi R) F hF N
    (radialWeightedSchwartzTest ψ)
    (hc.of_isClosed_subset isClosed_closure (tsupport_radialWeightedSchwartzTest_subset ψ))
    ((tsupport_radialWeightedSchwartzTest_subset ψ).trans hs)
  have hi : (∫ r, ψ r * ((r : ℂ) ^ (11 : ℕ) *
        positiveRadiusExtension (homogeneousRadialAngularDerivative a N ha ha1 hk h u) r)) =
      ∫ r, ψ r * homogeneousRadialAngularDerivative a N ha ha1 hk h u r
        ∂physicalRadiusMeasure := by
    rw [← integral_Ioi_eq_of_zero_nonpositive _
      (fun r hr => by simp [hψ r hr])]
    calc
      (∫ r in Ioi (0 : ℝ), ψ r * ((r : ℂ) ^ (11 : ℕ) *
          positiveRadiusExtension (homogeneousRadialAngularDerivative a N ha ha1 hk h u) r)) =
          ∫ r in Ioi (0 : ℝ), (r ^ (11 : ℕ) : ℝ) • (ψ r *
            positiveRadiusExtension (homogeneousRadialAngularDerivative a N ha ha1 hk h u) r) := by
        apply integral_congr_ae
        filter_upwards [] with r
        simp only [Complex.real_smul, Complex.ofReal_pow]
        ring
      _ = _ := by
        symm
        simpa only [positiveRadiusExtension_coe] using integral_physicalRadiusMeasure
          (fun r => ψ r * positiveRadiusExtension
            (homogeneousRadialAngularDerivative a N ha ha1 hk h u) r)
  rw [hi, hweak, ← hF0]
  simpa only [radialTransposedTest_eq, radialWeightedSchwartzTest_apply, mul_assoc,
    mul_left_comm (ψ _)] using hclass.symm

/-- The classical exterior Nth radial derivative has the weighted L²
integrability required to exclude a nonzero fast outgoing component. -/
theorem homogeneousRadial_classical_weighted_square
    (a : ℝ) (N : ℕ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a N) (R : ℝ) (hR : 0 ≤ R) (F : ℕ → ℝ → ℂ)
    (hF : ∀ j r, r ∈ Ioi R → HasDerivAt (F j) (F (j + 1) r) r)
    (hF0 : F 0 = homogeneousAngularProjection a N ha ha1 hk h u) :
    IntegrableOn (fun r : ℝ => r ^ (11 : ℕ) * ‖F N r‖ ^ 2) (Ioi R) :=
  positiveRadiusExtension_weighted_square_tail _
    (homogeneousRadialAngularDerivative_memLp a N ha ha1 hk h hh u) R hR (F N)
    (homogeneousRadialAngularDerivative_eq_classical a N ha ha1 hk h hh u R hR F hF hF0)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialSmoothL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth radial channels of homogeneous-space vectors

Exterior ODE regularity supplies smoothness. The completed Fourier norm then
forces the classical top radial derivative to lie in L²(r¹¹dr), excluding
the nonintegrable fast asymptotic coefficient.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

theorem hasDerivAt_iteratedDeriv_on_open (U : Set ℝ) (hU : IsOpen U)
    (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) (r : ℝ) (hr : r ∈ U) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f r) r := by
  have hd := hf.differentiableOn_iteratedDerivWithin (m := j)
    (by exact_mod_cast ENat.natCast_lt_top j) hU.uniqueDiffOn
  have he : DifferentiableOn ℝ (iteratedDeriv j f) U := hd.congr
    (fun x hx => (iteratedDerivWithin_of_isOpen hU hx).symm)
  simpa only [iteratedDeriv_succ] using
    ((he r hr).differentiableAt (hU.mem_nhds hr)).hasDerivAt

/-- Smoothness only on the exterior suffices for the exact weighted L² bound. -/
theorem homogeneousAngularProjection_iteratedDeriv_integrable
    (a : ℝ) (N : ℕ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (hh : MemLp h 2 physicalSphereMeasure)
    (u : HomogeneousY a N) (R : ℝ) (hR : 0 ≤ R)
    (hsmooth : ContDiffOn ℝ ∞ (homogeneousAngularProjection a N ha ha1 hk h u) (Ioi R)) :
    IntegrableOn (fun r : ℝ => r ^ (11 : ℕ) *
      ‖iteratedDeriv N (homogeneousAngularProjection a N ha ha1 hk h u) r‖ ^ 2) (Ioi R) := by
  apply homogeneousRadial_classical_weighted_square a N ha ha1 hk h hh u R hR
    (fun j => iteratedDeriv j (homogeneousAngularProjection a N ha ha1 hk h u))
  · intro j r hr
    exact hasDerivAt_iteratedDeriv_on_open (Ioi R) isOpen_Ioi _ hsmooth j r hr
  · funext r
    rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicEigenL2
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted radial L² control of actual generator eigenmodes

Smoothness is derived from the projected ODE, and the top radial derivative
is then identified with the completed Cartesian derivative contraction.
-/

open Set MeasureTheory Filter Topology
open scoped ContDiff Laplacian NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_eigenvector_harmonic_topL2 (a b : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (m : ℕ)
    (q : HomogeneousY a N) (Q : ℝ → ℂ)
    (hq : ∀ x : E, homogeneousPhysicalCLM a N ha ha1 hk q x = Q ‖x‖)
    (w : HomogeneousY a N × HomogeneousY a N) (lam : ℂ)
    (hw : ∀ t : ℝ≥0, homogeneousComplexLinearizedStep a b N ha ha1 hk m q t w =
      Complex.exp (((t : ℝ) : ℂ) * lam) • w)
    (Y : E → ℂ) (eta : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(eta / (‖x‖ ^ 2 : ℝ)) * Y x)
    (R : ℝ) (hR : 0 ≤ R) (hQ : ContDiffOn ℝ ∞ Q (Ioi R)) :
    let f := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk w.1 x)
    let g := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk w.2 x)
    ContDiffOn ℝ ∞ f (Ioi R) ∧ ContDiffOn ℝ ∞ g (Ioi R) ∧
      IntegrableOn (fun r : ℝ => r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2) (Ioi R) ∧
      IntegrableOn (fun r : ℝ => r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2) (Ioi R) := by
  let f := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk w.1 x)
  let g := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk w.2 x)
  obtain ⟨hf, hg, heq⟩ := homogeneous_eigenvector_harmonic_channels
    a b N ha ha1 hk m q Q hq w lam hw Y eta hY hRay hEigen
  obtain ⟨hfs, hgs⟩ := harmonicRadialEigenpair_contDiffOn a b m Q f g eta lam hf hg heq R hR hQ
  have hYs := continuous_harmonicSphere Y hY
  have hh := memLp_star_harmonicSphere Y hYs
  refine ⟨hfs, hgs, ?_, ?_⟩
  · dsimp only [f] at hfs
    rw [← homogeneous_harmonic_projection a N ha ha1 hk w.1 Y] at hfs ⊢
    exact homogeneousAngularProjection_iteratedDeriv_integrable a N ha ha1 hk
      (fun z => star (Y z.1)) hh w.1 R hR hfs
  · dsimp only [g] at hgs
    rw [← homogeneous_harmonic_projection a N ha ha1 hk w.2 Y] at hgs ⊢
    exact homogeneousAngularProjection_iteratedDeriv_integrable a N ha ha1 hk
      (fun z => star (Y z.1)) hh w.2 R hR hgs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicPairEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual physical realization supplies boundedness and top energy for a smooth channel pair. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_harmonic_pair_bounded (a : ℝ) (N : ℕ)
    (ha : 0<a) (ha1 : a<1) (hk : 8<(N : ℝ))
    (u : HomogeneousY a N × HomogeneousY a N) (Y : E → ℂ)
    (hY : ∀ x : E, x≠0 → ContDiffAt ℝ ∞ Y x) :
    let A := fun f : HomogeneousY a N =>
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk f x)
    ∃ M : ℝ, 0≤M ∧ ∀ r, ‖(A u.1 r,A u.2 r)‖≤M := by
  intro A
  obtain ⟨Mf,hMf,hf⟩ := homogeneous_harmonic_channel_bounded a N ha ha1 hk u.1 Y hY
  obtain ⟨Mg,hMg,hg⟩ := homogeneous_harmonic_channel_bounded a N ha ha1 hk u.2 Y hY
  refine ⟨max Mf Mg,hMf.trans (le_max_left _ _),?_⟩
  intro r
  rw [Prod.norm_def]
  exact max_le_max (hf r) (hg r)

theorem homogeneous_harmonic_pair_topL2 (a : ℝ) (N : ℕ)
    (ha : 0<a) (ha1 : a<1) (hk : 8<(N : ℝ))
    (u : HomogeneousY a N × HomogeneousY a N) (Y : E → ℂ)
    (hY : ∀ x : E, x≠0 → ContDiffAt ℝ ∞ Y x)
    (hf : ContDiffOn ℝ ∞
      (harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk u.1 x)) (Ioi 0))
    (hg : ContDiffOn ℝ ∞
      (harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk u.2 x)) (Ioi 0)) :
    let A := fun f : HomogeneousY a N =>
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk f x)
    IntegrableOn (fun r => r^11*‖iteratedDeriv N (A u.1) r‖^2) (Ioi 0) ∧
    IntegrableOn (fun r => r^11*‖iteratedDeriv N (A u.2) r‖^2) (Ioi 0) := by
  intro A
  have hh := memLp_star_harmonicSphere Y (continuous_harmonicSphere Y hY)
  constructor
  · dsimp only [A]
    rw [← homogeneous_harmonic_projection a N ha ha1 hk u.1 Y] at hf ⊢
    exact homogeneousAngularProjection_iteratedDeriv_integrable a N ha ha1 hk
      (fun z => star (Y z.1)) hh u.1 0 le_rfl hf
  · dsimp only [A]
    rw [← homogeneous_harmonic_projection a N ha ha1 hk u.2 Y] at hg ⊢
    exact homogeneousAngularProjection_iteratedDeriv_integrable a N ha ha1 hk
      (fun z => star (Y z.1)) hh u.2 0 le_rfl hg

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLowerOrder
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Lowering the high Fourier exponent preserves the physical representative. -/

open MeasureTheory
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierWeight_lower (a j k : ℝ) (ha : 0 < a)
    (hj : 8 < j) (hjk : j ≤ k) (ξ : E) :
    homogeneousFourierWeight a j ξ ≤ 2 * homogeneousFourierWeight a k ξ := by
  have hp : ‖ξ‖ ^ (2*j) ≤ ‖ξ‖ ^ (2*(6-a)) + ‖ξ‖ ^ (2*k) := by
    by_cases h : ‖ξ‖ ≤ 1
    · by_cases hzero : ‖ξ‖ = 0
      · simp only [hzero, Real.zero_rpow (show 2*j ≠ 0 by linarith)]
        positivity
      · have hpow : ‖ξ‖ ^ (2*j) ≤ ‖ξ‖ ^ (2*(6-a)) :=
          Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hzero)) h
            (by linarith)
        exact hpow.trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
  unfold homogeneousFourierWeight
  have h0 : 0 ≤ ‖ξ‖ ^ (2*(6-a)) := by positivity
  have h1 : 0 ≤ ‖ξ‖ ^ (2*k) := by positivity
  have hsum : ‖ξ‖ ^ (2*(6-a)) + ‖ξ‖ ^ (2*j) ≤
      2 * (‖ξ‖ ^ (2*(6-a)) + ‖ξ‖ ^ (2*k)) := by linarith
  calc
    _ ≤ ((2*Real.pi)^12)⁻¹ * (2*(‖ξ‖ ^ (2*(6-a)) + ‖ξ‖ ^ (2*k))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem homogeneous_memLp_lower (a j k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hj : 8 < j) (hjk : j ≤ k) (u : HomogeneousY a k) :
    MemLp (fun ξ => u ξ) 2 (homogeneousFourierMeasure a j) := by
  have hk : 8 < k := hj.trans_le hjk
  have hmj := (continuous_homogeneousFourierWeight a j ha1 hj).measurable
  have hmk := (continuous_homogeneousFourierWeight a k ha1 hk).measurable
  have hmeas := (Lp.memLp u).aestronglyMeasurable.mono_ac
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk)
  have hum : AEStronglyMeasurable (fun ξ => u ξ) (homogeneousFourierMeasure a j) :=
    hmeas.mono_ac (withDensity_absolutelyContinuous volume _)
  apply (memLp_two_iff_integrable_sq_norm hum).mpr
  apply (integrable_withDensity_iff_integrable_smul' (μ := volume)
    hmj.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  simp only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a j _), smul_eq_mul]
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp
    (Lp.memLp u)
  have hw := (integrable_withDensity_iff_integrable_smul' (μ := volume)
    hmk.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hsq
  simp only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul] at hw
  apply (hw.const_mul 2).mono' (hmj.aestronglyMeasurable.mul (hmeas.norm.pow 2))
  filter_upwards [] with ξ
  dsimp only [Pi.mul_apply,Pi.pow_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (homogeneousFourierWeight_nonneg a j ξ) (sq_nonneg _))]
  calc
    _ ≤ (2 * homogeneousFourierWeight a k ξ) * ‖u ξ‖^2 :=
      mul_le_mul_of_nonneg_right (homogeneousFourierWeight_lower a j k ha hj hjk ξ)
        (sq_nonneg _)
    _ = _ := by ring

theorem exists_homogeneousLowerOrder (a j k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hj : 8 < j) (hjk : j ≤ k) (u : HomogeneousY a k) :
    ∃ v : HomogeneousY a j, ∀ x : E,
      homogeneousPhysicalCLM a j ha ha1 hj v x =
        homogeneousPhysicalCLM a k ha ha1 (hj.trans_le hjk) u x := by
  let h := homogeneous_memLp_lower a j k ha ha1 hj hjk u
  refine ⟨h.toLp (fun ξ => u ξ), ?_⟩
  have he := h.coeFn_toLp
  have hev := he.filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a j ha1 hj).ae_le
  intro x
  exact congrFun (inverseRadianFourier_congr_ae hev) x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicLowerEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A smooth harmonic channel of a high-order vector has every intermediate top energy. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_harmonic_pair_lower_topL2 (a : ℝ) (N J : ℕ)
    (ha : 0<a) (ha1 : a<1) (hk : 8<(N : ℝ)) (hJ : 8<(J : ℝ)) (hJN : J≤N)
    (u : HomogeneousY a N × HomogeneousY a N) (Y : E → ℂ)
    (hY : ∀ x : E, x≠0 → ContDiffAt ℝ ∞ Y x)
    (hf : ContDiffOn ℝ ∞
      (harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk u.1 x)) (Ioi 0))
    (hg : ContDiffOn ℝ ∞
      (harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk u.2 x)) (Ioi 0)) :
    let A := fun f : HomogeneousY a N =>
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a N ha ha1 hk f x)
    IntegrableOn (fun r => r^11*‖iteratedDeriv J (A u.1) r‖^2) (Ioi 0) ∧
    IntegrableOn (fun r => r^11*‖iteratedDeriv J (A u.2) r‖^2) (Ioi 0) := by
  obtain ⟨v,hv⟩ := exists_homogeneousLowerOrder a J N ha ha1 hJ (by exact_mod_cast hJN) u.1
  obtain ⟨w,hw⟩ := exists_homogeneousLowerOrder a J N ha ha1 hJ (by exact_mod_cast hJN) u.2
  have hfv : (fun x => homogeneousPhysicalCLM a J ha ha1 hJ v x) =
      (fun x => homogeneousPhysicalCLM a N ha ha1 hk u.1 x) := funext hv
  have hgw : (fun x => homogeneousPhysicalCLM a J ha ha1 hJ w x) =
      (fun x => homogeneousPhysicalCLM a N ha ha1 hk u.2 x) := funext hw
  have hf' := hf
  have hg' := hg
  rw [← hfv] at hf'
  rw [← hgw] at hg'
  have h := homogeneous_harmonic_pair_topL2 a J ha ha1 hJ (v,w) Y hY hf' hg'
  dsimp only at h ⊢
  simpa only [hfv,hgw] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousContourEigenfunction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Classical eigenfunctions from the actual finite contour generator

The finite-dimensional semigroup generator supplies classical two-channel
solutions, and a nonzero contour vector supplies a nonzero physical pair.
-/

open Set
open scoped Laplacian ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_physical_pair_nonzero (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (w : HomogeneousY a k × HomogeneousY a k) (hw : w ≠ 0) :
    ∃ x : E, homogeneousPhysicalCLM a k ha ha1 hk w.1 x ≠ 0 ∨
      homogeneousPhysicalCLM a k ha ha1 hk w.2 x ≠ 0 := by
  by_contra! h
  have h₁ : w.1 = 0 := by
    apply homogeneousPhysicalCLM_injective a k ha ha1 hk
    apply DFunLike.ext
    intro x
    simpa only [map_zero, ZeroAtInftyContinuousMap.zero_apply] using (h x).1
  have h₂ : w.2 = 0 := by
    apply homogeneousPhysicalCLM_injective a k ha ha1 hk
    apply DFunLike.ext
    intro x
    simpa only [map_zero, ZeroAtInftyContinuousMap.zero_apply] using (h x).2
  exact hw (Prod.ext h₁ h₂)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMatchedRadial
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Radial channels of the actual matched-profile contour generator

The profile is the already constructed matched stationary solution. Its
smoothness supplies the exterior hypothesis of the radial L² theorem.
-/

open Set MeasureTheory
open scoped ContDiff Laplacian

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_matched_contour_radial (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (w : P.range) (he : G w = lam • w)
    (Y : E → ℂ) (eta : ℂ)
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hRay : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hEigen : ∀ x : E, x ≠ 0 → Δ Y x = -(eta / (‖x‖ ^ 2 : ℝ)) * Y x) :
    let f := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM
      (radialShootingA n) N ha ha1 hk (w : HomogeneousY (radialShootingA n) N ×
        HomogeneousY (radialShootingA n) N).1 x)
    let g := harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM
      (radialShootingA n) N ha ha1 hk (w : HomogeneousY (radialShootingA n) N ×
        HomogeneousY (radialShootingA n) N).2 x)
    IsHarmonicRadialEigenpair (radialShootingA n) (radialShootingB (profileMatchingParameter z))
        (n + radialInnerShootingThreshold) (radialMatchedProfile n z) eta lam f g ∧
      ContDiffOn ℝ ∞ f (Ioi 0) ∧ ContDiffOn ℝ ∞ g (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2) (Ioi 0) := by
  have hqr : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedProfile n z ‖x‖ := by
    simpa only [radialMatchedCartesian] using hq
  have hw := projectionSemigroup_eigenvector
    (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q) P hcomm hfin G hG lam w he
  have heq := (homogeneous_eigenvector_harmonic_channels
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
    (n + radialInnerShootingThreshold) q (radialMatchedProfile n z) hqr w lam hw
    Y eta hY hRay hEigen).2.2
  exact ⟨heq, homogeneous_eigenvector_harmonic_topL2
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
    (n + radialInnerShootingThreshold) q (radialMatchedProfile n z) hqr w lam hw
    Y eta hY hRay hEigen 0 le_rfl (radialMatchedProfile_contDiffOn n z hX hz)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFixedRadialModes
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed ninth-order radial energies for every finite generator eigenvector and Jordan pair. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_matched_contour_radialMode_fixed (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (w : P.range) (hw : w ≠ 0) (he : G w = lam • w) :
    ∃ ell : ℕ, Nonempty (RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam) := by
  let F : E → ℂ := fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x
  let H : E → ℂ := fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x
  have hF : Continuous F := (contDiff_homogeneousPhysical _ _ ha ha1 hk _).continuous
  have hH : Continuous H := (contDiff_homogeneousPhysical _ _ ha ha1 hk _).continuous
  have hw0 : (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) ≠ 0 := by
    intro h
    exact hw (Subtype.ext h)
  have hne : ∃ x : E, F x ≠ 0 ∨ H x ≠ 0 :=
    homogeneous_physical_pair_nonzero _ _ ha ha1 hk w hw0
  obtain ⟨ell, Y, r, hYs, hYr, hYe, hr, hm⟩ :=
    physical_pair_exists_spherical_eigenfunction F H hF hH hne
  obtain ⟨hpair, hfs, hgs, _, _⟩ := homogeneous_matched_contour_radial
    n z hX hz N ha ha1 hk q hq P hcomm hfin G hG lam w he
    Y ((ell : ℂ) * (ell + 10)) hYs hYr hYe
  have hqr : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedProfile n z ‖x‖ := by
    simpa only [radialMatchedCartesian] using hq
  have hw := projectionSemigroup_eigenvector
    (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q) P hcomm hfin G hG lam w he
  have hc2 := homogeneous_eigenvector_harmonic_channels
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
    (n + radialInnerShootingThreshold) q (radialMatchedProfile n z) hqr w lam hw
    Y ((ell : ℂ) * (ell + 10)) hYs hYr hYe
  let A := fun f : HomogeneousY (radialShootingA n) N =>
    harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk f x)
  have hwb := homogeneous_harmonic_pair_bounded (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) Y hYs
  have hN9 : 9 ≤ N := by
    have hh : 8 < N := by exact_mod_cast hk
    omega
  have htop := homogeneous_harmonic_pair_lower_topL2 (radialShootingA n) N 9 ha ha1 hk
    (by norm_num) hN9 (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N)
    Y hYs hfs hgs
  let u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) 9 (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam :=
    ⟨A (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1,
      A (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2,
      hc2.1,hc2.2.1,hpair,hfs,hgs,htop.1,htop.2,hwb,⟨r,hr,hm⟩⟩
  exact ⟨ell,⟨u⟩⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpecifiedRadialMode
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite-energy radial mode in any specified nonzero harmonic channel -/

open Set MeasureTheory
open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_matched_contour_specified_radialMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (w : P.range) (he : G w = lam • w)
    (ell : ℕ) (Y : E → ℂ)
    (hYs : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hYr : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hYe : ∀ x : E, x ≠ 0 → Δ Y x = -(((ell : ℂ) * (ell + 10)) / (‖x‖ ^ 2 : ℝ)) * Y x)
    (hne : ∃ r : ℝ, 0 < r ∧
      (harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk
        (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x) r ≠ 0 ∨
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk
        (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x) r ≠ 0)) :
    ∃ u : RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam,
      u.first = harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
        ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x) ∧
      u.second = harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
        ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x) := by
  obtain ⟨r, hr, hm⟩ := hne
  obtain ⟨hpair, hfs, hgs, _, _⟩ := homogeneous_matched_contour_radial
    n z hX hz N ha ha1 hk q hq P hcomm hfin G hG lam w he
    Y ((ell : ℂ) * (ell + 10)) hYs hYr hYe
  have hqr : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedProfile n z ‖x‖ := by
    simpa only [radialMatchedCartesian] using hq
  have hw := projectionSemigroup_eigenvector
    (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q) P hcomm hfin G hG lam w he
  have hc2 := homogeneous_eigenvector_harmonic_channels
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
    (n + radialInnerShootingThreshold) q (radialMatchedProfile n z) hqr w lam hw
    Y ((ell : ℂ) * (ell + 10)) hYs hYr hYe
  let A := fun f : HomogeneousY (radialShootingA n) N =>
    harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk f x)
  have hwb := homogeneous_harmonic_pair_bounded (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) Y hYs
  have hN9 : 9 ≤ N := by
    have hh : 8 < N := by exact_mod_cast hk
    omega
  have htop := homogeneous_harmonic_pair_lower_topL2 (radialShootingA n) N 9 ha ha1 hk
    (by norm_num) hN9 (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N)
    Y hYs hfs hgs
  let u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) 9 (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam :=
    ⟨A (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1,
      A (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2,
      hc2.1,hc2.2.1,hpair,hfs,hgs,htop.1,htop.2,hwb,⟨r,hr,hm⟩⟩
  exact ⟨u, rfl, rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact weighted velocity divergence identity for the true stationary profile. -/

namespace DefocusingNLS
open ProfileCertificate
open Set
open scoped ContDiff

theorem radialWeightedFlux_hasDerivAt (m : ℕ) (a b r : ℝ) (hr : r ≠ 0)
    (Q : ℝ → ℂ) (hQ : DifferentiableAt ℝ Q r)
    (hD : DifferentiableAt ℝ (deriv Q) r)
    (hEq : deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
      Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
        oddPowerNonlinearity m (Q r)) :
    HasDerivAt (radialWeightedFlux Q)
      ((6-2*a)*Complex.normSq (Q r)-11/r*radialWeightedFlux Q r) r := by
  have hμ : HasDerivAt (fun t => Complex.normSq (Q t))
      (2*(star (Q r)*deriv Q r).re) r := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
    refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
    · beta_reduce
      simp [Complex.normSq_apply,Complex.mul_re]
    · simp [Complex.mul_re]
      ring
  have hJ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hD.hasDerivAt)
  have hF := (((hasDerivAt_id r).div_const 2).mul hμ).add (hJ.const_mul 2)
  change HasDerivAt (radialWeightedFlux Q) _ r at hF
  apply hF.congr_deriv
  have hi := congrArg Complex.im (congrArg (fun z : ℂ => star (Q r)*z) hEq)
  rw [oddPowerNonlinearity_eq] at hi
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,add_zero,sub_zero,zero_sub] at hi
  simp only [radialWeightedFlux,Complex.normSq_apply,Complex.imCLM_apply,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,id_eq]
  field_simp [hr] at hi ⊢
  nlinarith [hi]

theorem radialMatchedWeightedFlux_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialWeightedFlux (radialMatchedProfile n z))
      ((6-2*radialShootingA n)*Complex.normSq (radialMatchedProfile n z r)-
        11/r*radialWeightedFlux (radialMatchedProfile n z) r) r := by
  have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  apply radialWeightedFlux_hasDerivAt (n+radialInnerShootingThreshold)
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) r hr.ne' _
    (hs.differentiableAt (by simp))
    ((hs.derivWithin (m := 1) (by first | simp | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by simp))
  exact radialMatchedProfile_stationary n z hX hz r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFluxIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted radial velocity is the exact positive mass average. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialWeightedFlux_average (m : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : ContinuousOn Q (Icc 0 R))
    (hD : ContinuousOn (deriv Q) (Icc 0 R))
    (hQd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ Q r)
    (hDD : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv Q) r)
    (hEq : ∀ r ∈ Ioo 0 R,
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
          oddPowerNonlinearity m (Q r)) :
    radialWeightedFlux Q R=(6-2*a)*R*radialAverage (fun t => Complex.normSq (Q t)) R := by
  let F := fun r : ℝ => r^11*radialWeightedFlux Q r
  have hμ : ContinuousOn (fun t => Complex.normSq (Q t)) (Icc 0 R) :=
    Complex.continuous_normSq.comp_continuousOn hQ
  have hc : ContinuousOn F (Icc 0 R) := by
    dsimp only [F,radialWeightedFlux]
    fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt F ((6-2*a)*(Complex.normSq (Q r)*r^11)) r := by
    have hh := ((hasDerivAt_id r).pow 11).mul
      (radialWeightedFlux_hasDerivAt m a b r hr.1.ne' Q (hQd r hr) (hDD r hr) (hEq r hr))
    apply hh.congr_deriv
    dsimp only [id_eq,Pi.pow_apply]
    field_simp [hr.1.ne']
    ring
  have hsrc : ContinuousOn (fun r : ℝ => (6-2*a)*(Complex.normSq (Q r)*r^11))
      (Icc 0 R) := continuousOn_const.mul (hμ.mul (continuous_id.pow 11).continuousOn)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc hd
    (hsrc.intervalIntegrable_of_Icc hR.le)
  have he : R^11*radialWeightedFlux Q R=
      (6-2*a)*(R^12*radialAverage (fun t => Complex.normSq (Q t)) R) := by
    rw [radialAverage_scaling,← intervalIntegral.integral_const_mul]
    simpa only [F,zero_pow (by norm_num : 11 ≠ 0),zero_mul,sub_zero] using hi.symm
  apply mul_left_cancel₀ (pow_ne_zero 11 hR.ne')
  rw [he]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedVelocity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The mass-average velocity formula for the actual matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedProfile_deriv_eq_inner (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : r < innerBoundaryRadius) :
    deriv (radialMatchedProfile n z) r=
      deriv (radialShootingInnerComplex n (profileMatchingParameter z)) r := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Iio_mem_nhds hr] with t ht
  exact ite_eq_left ht.le

theorem radialMatchedProfile_derivative_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (deriv (radialMatchedProfile n z)) (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    have hB : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
    have hI := radialShootingInner_derivative_continuousOn n (profileMatchingParameter z)
      0 (show (0 : ℝ) ∈ Icc 0 innerBoundaryRadius from ⟨le_rfl,hB.le⟩)
    have hN : Icc (0 : ℝ) innerBoundaryRadius ∈ nhdsWithin 0 (Icc 0 R) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB)] with t ht htB
      exact ⟨ht.1,htB.le⟩
    apply (hI.mono_of_mem_nhdsWithin hN).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB)] with t ht
      exact radialMatchedProfile_deriv_eq_inner n z t ht
    · exact radialMatchedProfile_deriv_eq_inner n z 0 hB
  · have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hp).contDiffAt
      (Ioi_mem_nhds hp)
    exact (hs.derivWithin (m := 0) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuousAt.continuousWithinAt

theorem radialMatchedWeightedFlux_average (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R) :
    radialWeightedFlux (radialMatchedProfile n z) R=
      (6-2*radialShootingA n)*R*
        radialAverage (fun t => Complex.normSq (radialMatchedProfile n z t)) R := by
  apply radialWeightedFlux_average (n+radialInnerShootingThreshold)
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) R hR
  · exact (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
  · exact radialMatchedProfile_derivative_continuousOn n z hX hz R
  · intro r hr
    exact radialMatchedProfile_differentiable n z hX hz r
  · intro r hr
    have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hr.1).contDiffAt
      (Ioi_mem_nhds hr.1)
    exact (hs.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  · intro r hr
    exact radialMatchedProfile_stationary n z hX hz r hr.1

theorem radialMatchedVelocity_formula (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R) :
    R/2+2*(star (radialMatchedProfile n z R)*deriv (radialMatchedProfile n z) R).im /
      Complex.normSq (radialMatchedProfile n z R)=
      radialVelocity (6-2*radialShootingA n) (fun r => ‖radialMatchedProfile n z r‖) R := by
  have hN : Complex.normSq (radialMatchedProfile n z R) ≠ 0 := by
    exact (Complex.normSq_pos.mpr (radialMatchedProfile_ne_zero n z hX R hR.le)).ne'
  have hF := radialMatchedWeightedFlux_average n z hX hz R hR
  unfold radialVelocity radialVelocityRatio
  simp only [Complex.sq_norm]
  dsimp only [radialWeightedFlux] at hF
  field_simp [hN]
  nlinarith [hF]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAmplitudePotentialDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact potential derivative used in the pressure transport estimate. -/

namespace DefocusingNLS

theorem radialAmplitudePotential_hasDerivAt (c b d : ℝ) (A : ℝ → ℝ)
    (hA : Continuous A) (r : ℝ) (hr : r ≠ 0) (hAr : A r ≠ 0)
    (hd : HasDerivAt A d r) :
    HasDerivAt (radialAmplitudePotential c b A)
      (r*(1/8-c/2*(radialVelocity c A r/r)+
        11/2*(radialVelocity c A r/r)^2)+(radialVelocity c A r)^2*d/A r) r := by
  have hw := radialVelocity_hasDerivAt_local c d A hA r hr hAr hd
  have hv := ((((hasDerivAt_id r).pow 2).div_const 16).const_add b).sub
    ((hw.pow 2).div_const 4)
  refine (hv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp only [radialAmplitudePotential,radialVelocity,Pi.sub_apply,Pi.add_apply,
      Pi.div_apply,Pi.pow_apply,id_eq]
    ring
  · dsimp only [radialVelocity,id_eq]
    field_simp [hr,hAr]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual amplitude and flow satisfy the real transport and potential identities. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedAmplitude_contDiffOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ContDiffOn ℝ ∞ (fun r => ‖radialMatchedProfile n z r‖) (Ioi 0) :=
  (radialMatchedProfile_contDiffOn n z hX hz).norm ℝ
    (fun r hr => radialMatchedProfile_ne_zero n z hX r hr.le)

theorem radialMatchedVelocity_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let A := fun r => ‖radialMatchedProfile n z r‖
    let w := radialVelocity (6-2*radialShootingA n) A
    HasDerivAt w (6-2*radialShootingA n-11/r*w r-2*w r*deriv A r/A r) r := by
  dsimp only
  have hA := ((radialMatchedAmplitude_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  have hd := (hA.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).hasDerivAt
  have hc := (radialMatchedProfile_differentiable n z hX hz).continuous.norm
  have hn := norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le)
  apply (radialVelocity_hasDerivAt_local _ _ _ hc r hr.ne' hn hd).congr_deriv
  dsimp only [radialVelocity]
  field_simp [hr.ne']

theorem radialMatchedPotential_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let A := fun r => ‖radialMatchedProfile n z r‖
    let c := 6-2*radialShootingA n
    let w := radialVelocity c A
    HasDerivAt (radialAmplitudePotential c (radialShootingB (profileMatchingParameter z)) A)
      (r*(1/8-c/2*(w r/r)+11/2*(w r/r)^2)+(w r)^2*deriv A r/A r) r := by
  dsimp only
  have hA := ((radialMatchedAmplitude_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  exact radialAmplitudePotential_hasDerivAt _ _ _ _
    (radialMatchedProfile_differentiable n z hX hz).continuous.norm r hr.ne'
    (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le))
    (hA.differentiableAt (by simp)).hasDerivAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAmplitudeEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real amplitude equation of the actual stationary matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem complexAmplitude_first_derivative (Q : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) (hn : Q r ≠ 0) :
    ‖Q r‖*deriv (fun t => ‖Q t‖) r=(star (Q r)*deriv Q r).re := by
  have hA := hQ.norm ℂ hn
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
  have hμ : HasDerivAt (fun t => ‖Q t‖^2)
      (2*(star (Q r)*deriv Q r).re) r := by
    refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
    · beta_reduce
      simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
    · simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,
        Complex.star_def,Complex.conj_re,Complex.conj_im]
      ring
  have he := (hA.hasDerivAt.pow 2).unique hμ
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  linarith

theorem radial_amplitude_balance (A d dd w r b P R J N U : ℝ) (hA : A ≠ 0)
    (hfirst : A*d=R) (hsecond : d^2+A*dd=N+U)
    (hgeom : R^2+J^2=A^2*N)
    (hODE : U+11/r*R-r/2*J+b*A^2=P*A^2)
    (hw : w=r/2+2*J/A^2) :
    -dd-11/r*d+P*A=(b+r^2/16-w^2/4)*A := by
  have hw2 : A^4*w^2=r^2/4*A^4+2*r*J*A^2+4*J^2 := by
    rw [hw]
    field_simp [hA]
    ring
  have hD : A^3*(-dd-11/r*d+P*A-(b+r^2/16-w^2/4)*A)=0 := by
    linear_combination -A^2*hsecond+hgeom+(R+A*d-11/r*A^2)*hfirst-A^2*hODE+hw2/4
  have he := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero 3 hA)
  linarith

theorem radialMatchedAmplitude_second_identity (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let Q := radialMatchedProfile n z
    let A := fun t => ‖Q t‖
    (deriv A r)^2+A r*deriv (deriv A) r=
      Complex.normSq (deriv Q r)+(star (Q r)*deriv (deriv Q) r).re := by
  dsimp only
  have hQ := ((radialMatchedProfile_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  have hA := ((radialMatchedAmplitude_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  have hQA := hQ.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hQD := (hQ.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hAA := hA.differentiableAt (by simp)
  have hAD := (hA.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hleft := hAA.hasDerivAt.mul hAD.hasDerivAt
  have hright := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
    (hQA.hasDerivAt.star.mul hQD.hasDerivAt)
  have he : (fun t => ‖radialMatchedProfile n z t‖*
      deriv (fun s => ‖radialMatchedProfile n z s‖) t) =ᶠ[nhds r]
      (fun t => (star (radialMatchedProfile n z t)*deriv (radialMatchedProfile n z) t).re) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact complexAmplitude_first_derivative _ t
      (radialMatchedProfile_differentiable n z hX hz t)
      (radialMatchedProfile_ne_zero n z hX t ht.le)
  have hh := hleft.unique (hright.congr_of_eventuallyEq he)
  simpa only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply,pow_two,neg_mul,sub_neg_eq_add] using hh

theorem radialMatchedAmplitude_stationary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let A := fun t => ‖radialMatchedProfile n z t‖;
    -deriv (deriv A) r-11/r*deriv A r+(A r)^(2*(n+radialInnerShootingThreshold))*A r=
      radialAmplitudePotential (6-2*radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) A r*A r := by
  let Q := radialMatchedProfile n z
  let A := fun t => ‖Q t‖
  let R := (star (Q r)*deriv Q r).re
  let J := (star (Q r)*deriv Q r).im
  have hgeom : R^2+J^2=(A r)^2*Complex.normSq (deriv Q r) := by
    calc
      _ = Complex.normSq (star (Q r)*deriv Q r) := by
        simp only [R,J,Complex.normSq_apply,pow_two]
      _ = _ := by
        rw [Complex.normSq_eq_norm_sq,norm_mul,norm_star,mul_pow]
        change ‖Q r‖^2*‖deriv Q r‖^2=‖Q r‖^2*Complex.normSq (deriv Q r)
        rw [Complex.sq_norm (deriv Q r)]
  have hODE := congrArg Complex.re
    (congrArg (fun v : ℂ => star (Q r)*v) (radialMatchedProfile_stationary n z hX hz r hr))
  rw [oddPowerNonlinearity_eq] at hODE
  have hreal : (star (Q r)*deriv (deriv Q) r).re+11/r*R-r/2*J+
      radialShootingB (profileMatchingParameter z)*(A r)^2=
        (A r)^(2*(n+radialInnerShootingThreshold))*(A r)^2 := by
    dsimp only [R,J,A,Q]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,add_zero,sub_zero,zero_sub] at hODE
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    nlinarith [hODE]
  have hbalance := radial_amplitude_balance (A r) (deriv A r) (deriv (deriv A) r)
    (radialVelocity (6-2*radialShootingA n) A r) r
    (radialShootingB (profileMatchingParameter z))
    ((A r)^(2*(n+radialInnerShootingThreshold))) R J
    (Complex.normSq (deriv Q r)) (star (Q r)*deriv (deriv Q) r).re
    (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le))
    (complexAmplitude_first_derivative Q r (radialMatchedProfile_differentiable n z hX hz r)
      (radialMatchedProfile_ne_zero n z hX r hr.le))
    (radialMatchedAmplitude_second_identity n z hX hz r hr) hgeom hreal (by
      simpa only [J,A,Q,Complex.sq_norm] using (radialMatchedVelocity_formula n z hX hz r hr).symm)
  dsimp only [radialAmplitudePotential,radialVelocity] at hbalance ⊢
  convert hbalance using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorVelocity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exterior velocity and deformation depend only on the canonical logarithmic jet. -/

namespace DefocusingNLS
open ProfileCertificate

theorem complex_logDerivative_re (q d : ℂ) :
    (d/q).re=(star q*d).re/Complex.normSq q := by
  simp only [Complex.div_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem complex_logDerivative_im (q d : ℂ) :
    (d/q).im=(star q*d).im/Complex.normSq q := by
  simp only [Complex.div_im,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem radialPhysicalExterior_logDerivative (ν : ℂ) (Z : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : r ≠ 0) (hZ : (Z (Real.log r)).1 ≠ 0) :
    radialPhysicalExteriorSlope ν Z r/radialPhysicalExterior ν Z r=
      (ν+(Z (Real.log r)).2/(Z (Real.log r)).1)/(r : ℂ) := by
  unfold radialPhysicalExteriorSlope radialPhysicalExterior
  have hrC := Complex.ofReal_ne_zero.mpr hr
  field_simp [Complex.exp_ne_zero,hZ,hrC]

theorem radialMatchedProfile_logDerivative (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold)
      (radialShootingM z) (Real.log innerBoundaryRadius)
    deriv (radialMatchedProfile n z) r/radialMatchedProfile n z r=
      (ν+(Z (Real.log r)).2/(Z (Real.log r)).1)/(r : ℂ) := by
  dsimp only
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  rw [(radialMatchedProfile_hasDerivAt n z hX hz r hrp).deriv]
  simp only [radialMatchedJet,radialMatchedProfile,ite_eq_right hr.not_ge,
    radialShootingPhysicalJet,radialPhysicalJet,radialShootingExteriorProfile]
  exact radialPhysicalExterior_logDerivative _ _ r hrp.ne'
    (((radialExteriorCanonical_spec hX).2.2 (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr.le)).1)

theorem radialMatchedAmplitude_logDerivative (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    deriv (fun t => ‖radialMatchedProfile n z t‖) r/‖radialMatchedProfile n z r‖=
      (deriv (radialMatchedProfile n z) r/radialMatchedProfile n z r).re := by
  have hn := norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le)
  rw [complex_logDerivative_re,← Complex.sq_norm]
  have hh := complexAmplitude_first_derivative _ r
    (radialMatchedProfile_differentiable n z hX hz r)
    (radialMatchedProfile_ne_zero n z hX r hr.le)
  rw [← hh]
  field_simp [hn]

theorem radialMatchedVelocity_logarithmic (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold)
      (radialShootingM z) (Real.log innerBoundaryRadius)
    let ξ := (Z (Real.log r)).2/(Z (Real.log r)).1
    let w := radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖)
    w r/r=1/2+2/r^2*(ν.im+ξ.im) := by
  dsimp only
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hw := radialMatchedVelocity_formula n z hX hz r hrp
  rw [mul_div_assoc] at hw
  rw [← complex_logDerivative_im,radialMatchedProfile_logDerivative n z hX hz r hr] at hw
  simp only [Complex.div_ofReal_im,Complex.add_im] at hw
  rw [← hw]
  field_simp [hrp.ne']

theorem radialMatchedDeformation_logarithmic (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n+radialInnerShootingThreshold) z
    let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold)
      (radialShootingM z) (Real.log innerBoundaryRadius)
    let ξ := (Z (Real.log r)).2/(Z (Real.log r)).1
    let w := radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖)
    deriv w r=1/2-ξ.re-2/r^2*(ν.im+ξ.im)*(11+2*ν.re+2*ξ.re) := by
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold)
    (radialShootingM z) (Real.log innerBoundaryRadius)
  let ξ := (Z (Real.log r)).2/(Z (Real.log r)).1
  let A := fun t => ‖radialMatchedProfile n z t‖
  let c := 6-2*radialShootingA n
  let w := radialVelocity c A
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hwr : w r/r=1/2+2/r^2*(ν.im+ξ.im) :=
    radialMatchedVelocity_logarithmic n z hX hz r hr
  have hAr := radialMatchedAmplitude_logDerivative n z hX hz r hrp
  rw [radialMatchedProfile_logDerivative n z hX hz r hr] at hAr
  simp only [Complex.div_ofReal_re,Complex.add_re] at hAr
  have hwval : w r=(1/2+2/r^2*(ν.im+ξ.im))*r := (div_eq_iff hrp.ne').1 hwr
  have hc : c=6+ν.re := by
    have hν := congrArg Complex.re (radialShootingNu_physical n z)
    norm_num [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im] at hν
    dsimp only [c,ν]
    linarith
  have hd := radialMatchedVelocity_hasDerivAt n z hX hz r hrp
  change deriv w r=_
  calc
    deriv w r=c-11*(w r/r)-2*w r*(deriv A r/A r) := by rw [hd.deriv]; ring
    _ = _ := by
      rw [hwr,hAr,hwval,hc]
      change 6+ν.re-11*(1/2+2/r^2*(ν.im+ξ.im))-
        2*((1/2+2/r^2*(ν.im+ξ.im))*r)*((ν.re+ξ.re)/r)=_
      field_simp [hrp.ne']
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMovingTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform outgoing convergence can be evaluated at radii tending to infinity. -/

open Set Filter
namespace DefocusingNLS

theorem radial_uniform_moving_limit {E : Type*} [MetricSpace E]
    (F : ℕ → ℝ → E) (f : ℝ → E) (m : E) (L : ℝ)
    (hF : TendstoUniformlyOn F f atTop (Ici L))
    (hf : Tendsto f atTop (nhds m)) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => F n (t n)) atTop (nhds m) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hu := (Metric.tendstoUniformlyOn_iff.mp hF) (ε/2) (by positivity)
  have hv := (Metric.tendsto_nhds.mp (hf.comp ht)) (ε/2) (by positivity)
  have hL := ht.eventually (eventually_ge_atTop L)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (hv.and hL))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hN n hn
  have h4 := h1 (t n) h3
  calc
    dist (F n (t n)) m ≤ dist (F n (t n)) (f (t n))+dist (f (t n)) m :=
      dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add (by simpa only [dist_comm] using h4) h2
    _ = ε := by ring

theorem radialFreeSlowJet_tendsto (q m : ℂ) (hq : -1 < q.re) :
    Tendsto (radialFreeSlowJet q m) atTop (nhds (m,0)) := by
  obtain ⟨C,_hC,hbound⟩ := radialFreeSlowJet_remainder q m hq 0
  have he : Tendsto (fun t : ℝ => C*Real.exp (-4*t)) atTop (nhds 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ)<4 by norm_num))).const_mul C
    simpa only [mul_zero,neg_mul,Function.comp_def,id_eq] using hh
  have hd : Tendsto
      (fun t => radialFreeSlowJet q m t-radialPolynomialJet (radialFreeExpansion (-2*q) m 1) t)
      atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ he
    filter_upwards [eventually_ge_atTop (Real.log 4/2)] with t ht
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,show -(2*(2 : ℝ))*t = -4*t by ring]
      using hbound t ht
  have hp : Tendsto (radialPolynomialJet (radialFreeExpansion (-2*q) m 1))
      atTop (nhds (m,0)) := by
    simpa only [radialFreeExpansion_constant] using
      radialPolynomialJet_tendsto (radialFreeExpansion (-2*q) m 1)
  simpa only [sub_add_cancel,zero_add] using hd.add hp

theorem radialShooting_moving_tail (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileCertificate.ProfileMatchingBall)
    (z₀ : ProfileCertificate.ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => radialExteriorCanonical (radialShootingNu (s i) (z i))
      (s i) (radialShootingM (z i)) (Real.log innerBoundaryRadius) (t i))
      atTop (nhds (radialShootingM z₀,0)) := by
  have hq := continuous_radialShootingQ.continuousAt.tendsto.comp hz
  have hm := continuous_radialShootingM.continuousAt.tendsto.comp hz
  have hν : Tendsto (fun i => radialShootingNu (s i) (z i))
      atTop (nhds (-2*radialShootingQ z₀)) := by
    simpa only [radialShootingNu,Function.comp_def,sub_zero] using!
      (hq.const_mul (-2)).sub
        ((tendsto_one_div_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1/(n : ℂ)) atTop (nhds 0)).comp hs.tendsto_atTop)
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hq0 : -1 < (radialShootingQ z₀).re := by simp [radialShootingQ]
  have hconv := (radialExteriorCanonical_H_limit_subsequence s hs
    (fun i => radialShootingNu (s i) (z i)) (fun i => radialShootingM (z i))
    (radialShootingQ z₀) (radialShootingM z₀) hq0 hν hm δ ρ
    (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  exact radial_uniform_moving_limit _ _ _ _ hconv
    (radialFreeSlowJet_tendsto _ _ hq0) t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMovingDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Both actual radial deformation eigenvalues approach one half along escaping tails. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_moving_deformation (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) (r : ℕ → ℝ)
    (hr : Tendsto r atTop atTop)
    (hX : ∀ i, HasRadialExterior
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i))
      (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0) :
    let w := fun i => radialVelocity (6-2*radialShootingA (s i))
      (fun t => ‖radialMatchedProfile (s i) (z i) t‖)
    Tendsto (fun i => w i (r i)/r i) atTop (nhds (1/2 : ℝ)) ∧
    Tendsto (fun i => deriv (w i) (r i)) atTop (nhds (1/2 : ℝ)) := by
  intro w
  let N := fun i => s i+radialInnerShootingThreshold
  have hN : StrictMono N := fun i j hij => Nat.add_lt_add_right (hs hij) _
  let ν := fun i => radialShootingNu (N i) (z i)
  let Z := fun i => radialExteriorCanonical (ν i) (N i) (radialShootingM (z i))
    (Real.log innerBoundaryRadius)
  let ξ := fun i => (Z i (Real.log (r i))).2/(Z i (Real.log (r i))).1
  have hjet := radialShooting_moving_tail N hN z z₀ hz
    (fun i => Real.log (r i)) (Real.tendsto_log_atTop.comp hr)
  have hξ : Tendsto ξ atTop (nhds (0 : ℂ)) := by
    simpa only [zero_div,Pi.div_apply,ξ,Z,ν] using!
      hjet.snd_nhds.div hjet.fst_nhds (radialShootingM_ne_zero z₀)
  have hν := radialShootingNu_subsequence_tendsto N hN z z₀ hz
  have hscale : Tendsto (fun i => 2/(r i)^2) atTop (nhds (0 : ℝ)) := by
    have hh := ((tendsto_inv_atTop_zero.comp hr).pow 2).const_mul 2
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,Function.comp_def,inv_pow,div_eq_mul_inv] using hh
  have hνr := (Complex.continuous_re.tendsto (-2*radialShootingQ z₀)).comp hν
  have hνi := (Complex.continuous_im.tendsto (-2*radialShootingQ z₀)).comp hν
  have hξr := (Complex.continuous_re.tendsto (0 : ℂ)).comp hξ
  have hξi := (Complex.continuous_im.tendsto (0 : ℂ)).comp hξ
  have htan : Tendsto (fun i => 1/2+2/(r i)^2*((ν i).im+(ξ i).im))
      atTop (nhds (1/2 : ℝ)) := by
    have hh := (tendsto_const_nhds (x := (1/2 : ℝ))).add (hscale.mul (hνi.add hξi))
    simpa only [Complex.zero_im,add_zero,zero_mul,add_zero,Function.comp_def,ν] using! hh
  have hrad : Tendsto (fun i => 1/2-(ξ i).re-
      2/(r i)^2*((ν i).im+(ξ i).im)*(11+2*(ν i).re+2*(ξ i).re))
      atTop (nhds (1/2 : ℝ)) := by
    have hh := ((tendsto_const_nhds (x := (1/2 : ℝ))).sub hξr).sub
      ((hscale.mul (hνi.add hξi)).mul
        (((tendsto_const_nhds (x := (11 : ℝ))).add (hνr.const_mul 2)).add (hξr.const_mul 2)))
    simpa only [Complex.zero_re,Complex.zero_im,sub_zero,zero_mul,Function.comp_def,ν] using! hh
  constructor
  · apply htan.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop innerBoundaryRadius)] with i hi
    exact (radialMatchedVelocity_logarithmic (s i) (z i) (hX i) (hmatch i) (r i) hi).symm
  · apply hrad.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop innerBoundaryRadius)] with i hi
    exact (radialMatchedDeformation_logarithmic (s i) (z i) (hX i) (hmatch i) (r i) hi).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCompactEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Evaluation of the true canonical family at a converging exterior radius. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radial_uniform_local_evaluation {E : Type*} [MetricSpace E]
    (F : ℕ → ℝ → E) (f : ℝ → E) (L t₀ : ℝ)
    (hF : TendstoUniformlyOn F f atTop (Ici L)) (hf : ContinuousAt f t₀)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (nhds t₀))
    (hmem : ∀ᶠ n in atTop, L ≤ t n) :
    Tendsto (fun n => F n (t n)) atTop (nhds (f t₀)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hu := (Metric.tendstoUniformlyOn_iff.mp hF) (ε/2) (by positivity)
  have hv := (Metric.tendsto_nhds.mp (hf.tendsto.comp ht)) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (hv.and hmem))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hN n hn
  have h4 := h1 (t n) h3
  calc
    dist (F n (t n)) (f t₀) ≤ dist (F n (t n)) (f (t n))+dist (f (t n)) (f t₀) :=
      dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add (by simpa only [dist_comm] using h4) h2
    _ = ε := by ring

theorem radialShooting_converging_radius (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) (r : ℕ → ℝ) (r₀ : ℝ)
    (hr : Tendsto r atTop (nhds r₀)) (hr₀ : innerBoundaryRadius ≤ r₀)
    (hrmem : ∀ᶠ i in atTop, innerBoundaryRadius ≤ r i) :
    Tendsto (fun i => radialExteriorCanonical (radialShootingNu (s i) (z i))
      (s i) (radialShootingM (z i)) (Real.log innerBoundaryRadius) (Real.log (r i)))
      atTop (nhds (radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀)
        (Real.log r₀))) := by
  have hν := radialShootingNu_subsequence_tendsto s hs z z₀ hz
  have hm := continuous_radialShootingM.continuousAt.tendsto.comp hz
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hq : -1 < (radialShootingQ z₀).re := by simp [radialShootingQ]
  have hconv := (radialExteriorCanonical_H_limit_subsequence s hs
    (fun i => radialShootingNu (s i) (z i)) (fun i => radialShootingM (z i))
    (radialShootingQ z₀) (radialShootingM z₀) hq hν hm δ ρ
    (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  have hrpos : 0 < r₀ := lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hr₀
  have hlog : Tendsto (fun i => Real.log (r i)) atTop (nhds (Real.log r₀)) :=
    (Real.continuousAt_log hrpos.ne').tendsto.comp hr
  apply radial_uniform_local_evaluation _ _ _ _ hconv
    (radialFreeSlowJet_hasDerivAt _ _ hq _).continuousAt _ hlog
  filter_upwards [hrmem] with i hi
  exact Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedInnerAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inner pressure bounds and endpoint data for the actual matched amplitude. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedAmplitude_eq_inner (n : ℕ) (z : ProfileMatchingBall) (r : ℝ)
    (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialMatchedProfile n z r‖=radialShootingInnerAmplitude n (profileMatchingParameter z) r := by
  rw [radialMatchedProfile,ite_eq_left hr.2]
  exact radialShootingInner_norm n (profileMatchingParameter z) r hr

theorem radialMatchedAmplitude_inner_bounds (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialMatchedProfile n z r‖ ∈ Icc (999/1000 : ℝ) 1 ∧
      ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) ≤ (1/2 : ℝ) := by
  rw [radialMatchedAmplitude_eq_inner n z r hr]
  have hi := (radialShootingInnerAmplitude_spec n (profileMatchingParameter z)).2.2.2.2.1 r
    (by simpa only [radialShootingInnerData_R] using hr)
  rw [radialShootingInnerData_p] at hi
  simp only [Nat.add_sub_cancel] at hi
  refine ⟨⟨?_,hi.1.2⟩,hi.2⟩
  have hl := (radialShootingInnerData n (profileMatchingParameter z)).lo_lower
  linarith [hi.1.1]

theorem radialMatchedAmplitude_derivative_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (deriv (fun r => ‖radialMatchedProfile n z r‖)) (Icc 0 R) := by
  have hQ : ContinuousOn (radialMatchedProfile n z) (Icc 0 R) :=
    (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
  have hD := radialMatchedProfile_derivative_continuousOn n z hX hz R
  have hn := Complex.continuous_re.comp_continuousOn (hQ.star.mul hD)
  have hd := hn.div hQ.norm (fun r hr => norm_ne_zero_iff.mpr
    (radialMatchedProfile_ne_zero n z hX r hr.1))
  apply hd.congr
  intro r hr
  apply (eq_div_iff (norm_ne_zero_iff.mpr
    (radialMatchedProfile_ne_zero n z hX r hr.1))).2
  change deriv (fun t => ‖radialMatchedProfile n z t‖) r*‖radialMatchedProfile n z r‖=
    (star (radialMatchedProfile n z r)*deriv (radialMatchedProfile n z) r).re
  simpa only [mul_comm] using complexAmplitude_first_derivative _ r
    (radialMatchedProfile_differentiable n z hX hz r)
    (radialMatchedProfile_ne_zero n z hX r hr.1)

theorem radialMatchedAmplitude_derivative_zero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    deriv (fun r => ‖radialMatchedProfile n z r‖) 0=0 := by
  have hQ0 : deriv (radialMatchedProfile n z) 0=0 := by
    rw [radialMatchedProfile_deriv_eq_inner n z 0
      (by linarith [innerBoundaryRadius_bounds.1])]
    exact radialShootingInner_derivative_zero n (profileMatchingParameter z)
  have hh := complexAmplitude_first_derivative _ 0
    (radialMatchedProfile_differentiable n z hX hz 0)
    (radialMatchedProfile_ne_zero n z hX 0 le_rfl)
  rw [hQ0,mul_zero,Complex.zero_re] at hh
  exact (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr
    (radialMatchedProfile_ne_zero n z hX 0 le_rfl))

theorem radialMatchedAmplitude_endpoint_derivative_nonpos (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    deriv (fun r => ‖radialMatchedProfile n z r‖) innerBoundaryRadius ≤ 0 := by
  let A := fun r => ‖radialMatchedProfile n z r‖
  have hR : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hmin : IsMinOn A (Icc 0 innerBoundaryRadius) innerBoundaryRadius := by
    intro r hr
    change ‖radialMatchedProfile n z innerBoundaryRadius‖ ≤ ‖radialMatchedProfile n z r‖
    rw [radialMatchedAmplitude_eq_inner n z r hr,
      radialMatchedAmplitude_eq_inner n z innerBoundaryRadius ⟨hR.le,le_rfl⟩]
    have hH := radialShootingInnerAmplitude_spec n (profileMatchingParameter z)
    have hv := hH.2.2.1
    rw [radialShootingInnerData_R] at hv
    rw [hv]
    exact (hH.2.2.2.2.1 r (by simpa only [radialShootingInnerData_R] using hr)).1.1
  have hdir : 0-innerBoundaryRadius ∈ posTangentConeAt (Icc 0 innerBoundaryRadius) innerBoundaryRadius :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) innerBoundaryRadius).segment_subset ⟨hR.le,le_rfl⟩ ⟨le_rfl,hR.le⟩)
  have hA := (radialMatchedProfile_differentiable n z hX hz innerBoundaryRadius).norm ℂ
    (radialMatchedProfile_ne_zero n z hX innerBoundaryRadius hR.le)
  have hn : 0 ≤ deriv A innerBoundaryRadius*(0-innerBoundaryRadius) := by
    simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,mul_comm] using!
      hmin.localize.hasFDerivWithinAt_nonneg hA.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hdir
  change deriv A innerBoundaryRadius ≤ 0
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMassConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of a profile gives uniform convergence of its mass weight. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralMass_uniform (R : ℝ) (Q : ℕ → ℝ → ℂ) (Q₀ : ℝ → ℂ)
    (hQ₀ : ContinuousOn Q₀ (Icc 0 R))
    (hQ : TendstoUniformlyOn Q Q₀ atTop (Icc 0 R)) :
    TendstoUniformlyOn (fun n r => ‖Q n r‖^2) (fun r => ‖Q₀ r‖^2)
      atTop (Icc 0 R) := by
  have hn := uniformContinuous_norm.comp_tendstoUniformlyOn hQ
  have hc := hQ₀.norm
  have hp := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (hn.tendstoLocallyUniformlyOn.mul₀ hn.tendstoLocallyUniformlyOn hc hc)
  convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (ext <;> simp [pow_two])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles converge on each fixed ball, including their mass weights. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_mass_uniform_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R : ℝ) :
    TendstoUniformlyOn (fun i r => ‖radialMatchedProfile (s i) (z i) r‖^2)
      (fun r => ‖radialMatchedFreeProfile z₀ r‖^2) atTop (Icc 0 R) :=
  spectralMass_uniform R _ _ (radialMatchedFreeProfile_continuousOn s hs z z₀ hz hX hm R)
    (radialMatchedProfile_uniform_limit s hs z z₀ hz R)

theorem radialMatchedFreeProfile_inner_lower (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    (999/1000 : ℝ) ≤ ‖radialMatchedFreeProfile z₀ r‖ := by
  have h := (radialMatchedProfile_uniform_limit s hs z z₀ hz innerBoundaryRadius).tendsto_at hr
  exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp h)
    (Eventually.of_forall (fun i => (radialMatchedAmplitude_inner_bounds (s i) (z i) r hr).1.1))

theorem radialMatchedFreeProfile_ne_zero (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℝ) (hr : 0 ≤ r) :
    radialMatchedFreeProfile z₀ r ≠ 0 := by
  by_cases hi : r ≤ innerBoundaryRadius
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (radialMatchedFreeProfile_inner_lower s hs z z₀ hz r ⟨hr,hi⟩))
  · obtain ⟨δ,ρ,hδ,_,_,_,_,hlower⟩ := radialShooting_free_annulus z₀
    rw [radialMatchedFreeProfile,ite_eq_right hi,radialShootingFreeExterior]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    exact norm_pos_iff.mp (hδ.trans (hlower (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) (lt_of_not_ge hi).le)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completed fixed-harmonic energy, including its exact angular-gradient contribution. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicRadialForget_smooth (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicRadialForget ell R (spectralHarmonicSmoothEmbedding ell R f)=
      spectralRadialSmoothEmbedding R f := by
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralUniformWeightBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A positive limiting density supplies uniform coercivity of its nearby weights. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralUniform_positive_bounds (R : ℝ) (q : ℕ → ℝ → ℝ) (q₀ : ℝ → ℝ)
    (hq₀ : ContinuousOn q₀ (Icc 0 R)) (hp : ∀ r ∈ Icc 0 R, 0 < q₀ r)
    (hlim : TendstoUniformlyOn q q₀ atTop (Icc 0 R)) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      (∀ r ∈ Icc 0 R, c ≤ q₀ r ∧ ‖q₀ r‖ ≤ M) ∧
      ∀ᶠ n in atTop, ∀ r ∈ Icc 0 R, c ≤ q n r ∧ ‖q n r‖ ≤ M := by
  obtain ⟨c,hc,hc₀⟩ := isCompact_Icc.exists_forall_le' hq₀ hp
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hq₀.norm
  let M := max 0 B+1
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hbn (r : ℝ) (hr : r ∈ Icc 0 R) : ‖q₀ r‖ ≤ B := hB ⟨r,hr,rfl⟩
  refine ⟨c/2,M,half_pos hc,hM,?_,?_⟩
  · intro r hr
    exact ⟨(half_le_self hc.le).trans (hc₀ r hr),
      (hbn r hr).trans (by dsimp [M] <;> linarith [le_max_right (0 : ℝ) B])⟩
  · have he := (Metric.tendstoUniformlyOn_iff.mp hlim) (min (c/2) 1)
      (lt_min (half_pos hc) zero_lt_one)
    filter_upwards [he] with n hn r hr
    have hd : ‖q n r-q₀ r‖ < min (c/2) 1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hn r hr
    constructor
    · have hx := (le_abs_self (q₀ r-q n r)).trans (le_of_lt (by
        simpa only [Real.norm_eq_abs,abs_sub_comm] using hd))
      have hy := hc₀ r hr
      have hz := min_le_left (c/2) (1 : ℝ)
      linarith
    · have ht := norm_le_norm_sub_add (q n r) (q₀ r)
      have hz := min_le_right (c/2) (1 : ℝ)
      have hb := hbn r hr
      dsimp only [M]
      linarith [le_max_right (0 : ℝ) B]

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

theorem radialMatched_uniform_weight_bounds (R : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
      (∀ r ∈ Icc 0 R, c ≤ ‖radialMatchedFreeProfile z₀ r‖^2 ∧
        ‖‖radialMatchedFreeProfile z₀ r‖^2‖ ≤ M) ∧
      ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R, c ≤ ‖radialMatchedProfile (s i) (z i) r‖^2 ∧
        ‖‖radialMatchedProfile (s i) (z i) r‖^2‖ ≤ M := by
  apply spectralUniform_positive_bounds R
    (fun i r => ‖radialMatchedProfile (s i) (z i) r‖^2)
    (fun r => ‖radialMatchedFreeProfile z₀ r‖^2)
    ((radialMatchedFreeProfile_continuousOn s hs z z₀ hz hX hm R).norm.pow 2)
  · intro r hr
    exact sq_pos_of_pos (norm_pos_iff.mpr (radialMatchedFreeProfile_ne_zero s hs z z₀ hz r hr.1))
  · exact radialMatched_mass_uniform_limit s hs z z₀ hz hX hm R

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPressureIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact weighted pressure in terms of the outgoing canonical amplitude. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let m := n+radialInnerShootingThreshold
    let Z := radialExteriorCanonical (radialShootingNu m z) m (radialShootingM z)
      (Real.log innerBoundaryRadius)
    r^2*(‖radialMatchedProfile n z r‖^(2*m)/radialShootingA n)=
      2*(m : ℝ)*‖(Z (Real.log r)).1‖^(2*m) := by
  intro m Z
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hmp : 0 < m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hν : radialShootingNu m z=
      -1/(m : ℂ)+2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    unfold radialShootingNu radialShootingQ
    ring
  have he : ‖radialMatchedProfile n z r‖^(2*m)=
      (1/r^2)*‖(Z (Real.log r)).1‖^(2*m) := by
    simp only [radialMatchedProfile,ite_eq_right hr.not_ge,radialShootingExteriorProfile,
      radialPhysicalExterior,norm_mul,mul_pow]
    rw [hν,radialPhysicalFactor_norm_power m hmp _ r hrp]
    simp only [Z,hν,m]
  rw [he]
  unfold radialShootingA
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmp.ne'
  change r^2*((1/r^2)*‖(Z (Real.log r)).1‖^(2*m)/(1/(2*(m : ℝ))))=_
  field_simp [hrp.ne',hm0]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPressureDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact Euler derivative of the exterior pressure. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure_derivative (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : innerBoundaryRadius < r) :
    let m := n+radialInnerShootingThreshold
    let Z := radialExteriorCanonical (radialShootingNu m z) m (radialShootingM z)
      (Real.log innerBoundaryRadius)
    let ξ := (Z (Real.log r)).2/(Z (Real.log r)).1
    let P := fun t => ‖radialMatchedProfile n z t‖^(2*m)/radialShootingA n
    r*deriv P r=P r*(-2+2*(m : ℝ)*ξ.re) := by
  intro m Z ξ P
  let A := fun t => ‖radialMatchedProfile n z t‖
  let ν := radialShootingNu m z
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hmp : 0 < m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmp.ne'
  have hAr : A r ≠ 0 := norm_ne_zero_iff.mpr
    (radialMatchedProfile_ne_zero n z hX r hrp.le)
  have hAs := ((radialMatchedAmplitude_contDiffOn n z hX hz) r hrp).contDiffAt
    (Ioi_mem_nhds hrp)
  have hdA : HasDerivAt A (deriv A r) r := (hAs.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).hasDerivAt
  have hlog := radialMatchedAmplitude_logDerivative n z hX hz r hrp
  rw [radialMatchedProfile_logDerivative n z hX hz r hr] at hlog
  simp only [Complex.div_ofReal_re] at hlog
  change deriv A r/A r=(ν+ξ).re/r at hlog
  have hpower : (A r)^(2*m-1)=(A r)^(2*m)/A r := by
    apply (eq_div_iff hAr).2
    rw [← pow_succ]
    congr 1
    omega
  have hdP := (hdA.pow (2*m)).div_const (radialShootingA n)
  change HasDerivAt P _ r at hdP
  have he : deriv P r=P r*(2*(m : ℝ))*(deriv A r/A r) := by
    rw [hdP.deriv,hpower]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [P,A]
    ring
  have hν : ν.re= -1/(m : ℝ) := by
    dsimp [ν,radialShootingNu,radialShootingQ]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [he,hlog,Complex.add_re,hν]
  field_simp [hrp.ne',hm0]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureRatio
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure lower bound at a slope maximum sharpens the velocity ratio to O(1/m). -/

open Set
namespace DefocusingNLS

theorem radial_pressure_power_comparison (m : ℕ) (hm : 0 < m) (x y : ℝ)
    (hy : 0 < y) (hxP : x^(2*m) ≤ (1/2 : ℝ))
    (hyP : (1/5 : ℝ) ≤ y^(2*m)) :
    x^2 ≤ (1+3/(2*(m : ℝ)))*y^2 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hy2 : 0 < y^2 := sq_pos_of_pos hy
  have hyp : 0 < (y^2)^m := pow_pos hy2 m
  have hp : (x^2/y^2)^m ≤ (5/2 : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ hyp).2
    rw [← pow_mul,← pow_mul]
    nlinarith [hxP,hyP]
  have hq0 : -1 ≤ x^2/y^2 := le_trans (by norm_num)
    (div_nonneg (sq_nonneg x) hy2.le)
  have hb := one_add_mul_sub_le_pow hq0 m
  have hq : x^2/y^2 ≤ ((m : ℝ)+3/2)/(m : ℝ) :=
    (le_div_iff₀ hmR).2 (by nlinarith [hb,hp])
  have he : ((m : ℝ)+3/2)/(m : ℝ)=1+3/(2*(m : ℝ)) := by
    field_simp [hmR.ne']
  rw [he] at hq
  exact (div_le_iff₀ hy2).1 hq

theorem radialVelocityRatio_pressure_bound (m : ℕ) (hm : 0 < m)
    (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (A : ℝ → ℝ) (hA : Continuous A)
    (hAr : 0 < A r) (hP : ∀ t ∈ Icc 0 r, (A t)^(2*m) ≤ (1/2 : ℝ))
    (hPr : (1/5 : ℝ) ≤ (A r)^(2*m)) :
    radialVelocityRatio c A r ≤ c/12*(1+3/(2*(m : ℝ))) := by
  have hb := radialAverage_mono (fun t => (A t)^2)
    (fun _ => (1+3/(2*(m : ℝ)))*(A r)^2) (hA.pow 2) continuous_const r hr
    (fun t ht => radial_pressure_power_comparison m hm (A t) (A r) hAr (hP t ht) hPr)
  rw [radialAverage_const] at hb
  unfold radialVelocityRatio
  apply (div_le_iff₀ (sq_pos_of_pos hAr)).2
  calc
    c*radialAverage (fun t => (A t)^2) r ≤
        c*((1+3/(2*(m : ℝ)))*(A r)^2/12) := mul_le_mul_of_nonneg_left hb hc
    _ = c/12*(1+3/(2*(m : ℝ)))*(A r)^2 := by ring

theorem radial_pressure_potential_polynomial (a q : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hqlo : (49/100 : ℝ) ≤ q) (hqhi : q ≤ 1/2+3*a/4) :
    1/8-(6-a)/2*q+11/2*q^2 ≤ 6*a := by
  have hfactor : 0 ≤ 11/2*((1/2+3*a/4)+q)-(6-a)/2 := by linarith
  have hmono := mul_nonneg (sub_nonneg.mpr hqhi) hfactor
  have haa := mul_nonneg ha (sub_nonneg.mpr ha1)
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureMaximum
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative maximum argument used to control inner pressure transport. -/

open Set Filter
namespace DefocusingNLS

theorem radial_local_max_second_nonpos (f : ℝ → ℝ) (x : ℝ)
    (hf : ContinuousAt f x) (hmax : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  have hh := radial_local_min_second_nonneg (fun t => -f t) x hf.neg hmax.neg
  have hn : deriv (fun t => -f t)=fun t => -deriv f t := deriv.neg'
  rw [hn] at hh
  change 0 ≤ deriv (-deriv f) x at hh
  rw [deriv.neg] at hh
  linarith

theorem radial_positive_slope_maximum (A : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hD : ContinuousOn (deriv A) (Icc 0 R))
    (hD0 : deriv A 0 ≤ 0) (hDR : deriv A R ≤ 0)
    (r : ℝ) (hr : r ∈ Icc 0 R) (hd : 0 < deriv A r) :
    ∃ x ∈ Ioo 0 R, 0 < deriv A x ∧
      (∀ t ∈ Icc 0 R, deriv A t ≤ deriv A x) ∧
      deriv (deriv A) x=0 ∧ deriv (deriv (deriv A)) x ≤ 0 := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) hD
  have hp : 0 < deriv A x := hd.trans_le (hm hr)
  have hx0 : 0 < x := by
    apply lt_of_le_of_ne hx.1
    intro he
    rw [← he] at hp
    exact (not_lt_of_ge hD0) hp
  have hxR : x < R := by
    apply lt_of_le_of_ne hx.2
    intro he
    rw [he] at hp
    exact (not_lt_of_ge hDR) hp
  have hl := hm.isLocalMax (Icc_mem_nhds hx0 hxR)
  exact ⟨x,⟨hx0,hxR⟩,hp,hm,hl.deriv_eq_zero,
    radial_local_max_second_nonpos _ x ((hD x hx).continuousAt (Icc_mem_nhds hx0 hxR)) hl⟩

theorem radial_amplitude_slope_max_relation (m : ℕ) (A V : ℝ → ℝ) (r d e v' : ℝ)
    (hr : r ≠ 0) (ha : 0 ≤ A r) (hd : 0 ≤ d) (he : e ≤ 0)
    (hA : HasDerivAt A d r) (hD : HasDerivAt (deriv A) 0 r)
    (hDD : HasDerivAt (deriv (deriv A)) e r) (hV : HasDerivAt V v' r)
    (hEq : (fun t => -deriv (deriv A) t-11/t*deriv A t+(A t)^(2*m+1))
      =ᶠ[nhds r] (fun t => V t*A t)) :
    (2*(m : ℝ))*(A r)^(2*m)*d ≤ V r*d+v'*A r := by
  have hquot := (hasDerivAt_const r (11 : ℝ)).div (hasDerivAt_id r) hr
  have hl := (hDD.neg.sub (hquot.mul hD)).add (hA.pow (2*m+1))
  have hh := hl.unique ((hV.mul hA).congr_of_eventuallyEq hEq)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.add_sub_cancel,
    mul_zero,add_zero,id_eq] at hh
  rw [hA.deriv] at hh
  simp only [zero_mul,mul_one,zero_sub,neg_div,neg_mul,sub_neg_eq_add] at hh
  have hpos := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 11) (sq_nonneg r)) hd
  have hP := mul_nonneg (pow_nonneg ha (2*m)) hd
  nlinarith [hh]

theorem radial_pressure_slope_bound (m : ℝ) (hm : 40 ≤ m)
    (A d P V w v' : ℝ) (ha : 0 < A) (ha1 : A ≤ 1) (hd : 0 ≤ d)
    (hP : (1/5 : ℝ) ≤ P) (hV : V+w^2 ≤ 4)
    (hmax : 2*m*P*d ≤ V*d+v'*A) (hv : v' ≤ 20/m+w^2*d/A) :
    d ≤ 100/m^2 := by
  have hm0 : 0 < m := by linarith
  have hva := mul_le_mul_of_nonneg_right hv ha.le
  have htwenty : 20/m*A ≤ 20/m := mul_le_of_le_one_right (by positivity) ha1
  have hcancel : w^2*d/A*A=w^2*d := by field_simp [ha.ne']
  rw [add_mul,hcancel] at hva
  have hmain : 2*m*P*d ≤ 4*d+20/m := by
    have hvd := mul_le_mul_of_nonneg_right hV hd
    nlinarith
  have hlower := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2*m)) hd
  have hmd : m/5*d ≤ 20/m := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hmd hm0.le
  have hdiv : 20/m*m=(20 : ℝ) := by field_simp [hm0.ne']
  rw [hdiv] at hfinal
  apply (le_div_iff₀ (sq_pos_of_pos hm0)).2
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPressureBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative inner potential estimates for the actual matched profiles. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingIndex_large (n : ℕ) (z : ProfileMatchingBall) :
    100 ≤ n+radialInnerShootingThreshold := by
  have hh := (radialShootingInnerData n (profileMatchingParameter z)).hp
  rw [radialShootingInnerData_p] at hh
  omega

theorem radialShootingC_eq (n : ℕ) (z : ProfileMatchingBall) :
    6-2*radialShootingA n=6-1/((n+radialInnerShootingThreshold : ℕ) : ℝ) :=
  (radialShootingInner_c_eq n (profileMatchingParameter z)).symm.trans
    (radialShootingInnerData_c n (profileMatchingParameter z))

theorem radialMatchedInnerPotential_bounds (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    let A := fun t => ‖radialMatchedProfile n z t‖
    let c := 6-2*radialShootingA n
    radialAmplitudePotential c (radialShootingB (profileMatchingParameter z)) A r ∈
      Icc (3/10 : ℝ) (1/2) ∧ (radialVelocity c A r)^2 ≤ 3 := by
  let A := fun t => ‖radialMatchedProfile n z t‖
  let c := 6-2*radialShootingA n
  have hc : c ∈ Icc (599/100 : ℝ) 6 := by
    rw [show c=(radialShootingInnerData n (profileMatchingParameter z)).c from
      (radialShootingInner_c_eq n (profileMatchingParameter z)).symm]
    exact (radialShootingInnerData n (profileMatchingParameter z)).hc
  have hb := (radialShooting_geometry (profileMatchingParameter z)).1
  have hA : Continuous A := (radialMatchedProfile_differentiable n z hX hz).continuous.norm
  have hAI (t : ℝ) (ht : t ∈ Icc 0 innerBoundaryRadius) :
      A t ∈ Icc (999/1000 : ℝ) 1 := (radialMatchedAmplitude_inner_bounds n z t ht).1
  have hV := radialAmplitudePotential_bounds c _ innerBoundaryRadius hc hb
    innerBoundaryRadius_bounds.2 A hA hAI r hr
  have hq := radialVelocityRatio_bounds c innerBoundaryRadius hc A hA hAI r hr
  have hr2 : r^2 ≤ 11 := ((sq_le_sq₀ hr.1 (hr.1.trans hr.2)).2 hr.2).trans
    innerBoundaryRadius_bounds.2
  have hq2 : (radialVelocityRatio c A r)^2 ≤ (51/100 : ℝ)^2 := by nlinarith [hq.1,hq.2]
  have hw := mul_le_mul hr2 hq2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 11)
  refine ⟨hV,?_⟩
  change (radialVelocity c A r)^2 ≤ 3
  rw [radialVelocity,mul_pow]
  exact hw.trans (by norm_num)

theorem radialMatchedPressureRatio_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius)
    (hP : (1/5 : ℝ) ≤ ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))) :
    radialVelocityRatio (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖) r ≤
      1/2+3/(4*((n+radialInnerShootingThreshold : ℕ) : ℝ)) := by
  let m := n+radialInnerShootingThreshold
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) (radialShootingIndex_large n z)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc := (radialShootingInnerData n (profileMatchingParameter z)).hc
  rw [radialShootingInner_c_eq] at hc
  have hh := radialVelocityRatio_pressure_bound m hm (6-2*radialShootingA n) r
    (by linarith [hc.1]) hr.1 (fun t => ‖radialMatchedProfile n z t‖)
    (radialMatchedProfile_differentiable n z hX hz).continuous.norm
    (norm_pos_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.1))
    (fun t ht => (radialMatchedAmplitude_inner_bounds n z t ⟨ht.1,ht.2.trans hr.2⟩).2) hP
  calc
    _ ≤ (6-2*radialShootingA n)/12*(1+3/(2*(m : ℝ))) := hh
    _ ≤ 6/12*(1+3/(2*(m : ℝ))) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc.2 (by norm_num)) (by positivity)
    _ = 1/2+3/(4*((n+radialInnerShootingThreshold : ℕ) : ℝ)) := by
      change 6/12*(1+3/(2*(m : ℝ)))=1/2+3/(4*(m : ℝ))
      field_simp [hmR.ne']
      ring

theorem radialMatchedPressure_potential_derivative_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : r ∈ Ioc 0 innerBoundaryRadius)
    (hP : (1/5 : ℝ) ≤ ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))) :
    let m := n+radialInnerShootingThreshold
    let A := fun t => ‖radialMatchedProfile n z t‖
    let c := 6-2*radialShootingA n
    let w := radialVelocity c A
    let V := radialAmplitudePotential c (radialShootingB (profileMatchingParameter z)) A
    deriv V r ≤ 20/(m : ℝ)+(w r)^2*deriv A r/A r := by
  let m := n+radialInnerShootingThreshold
  let A := fun t => ‖radialMatchedProfile n z t‖
  let c := 6-2*radialShootingA n
  let w := radialVelocity c A
  let q := radialVelocityRatio c A r
  let V := radialAmplitudePotential c (radialShootingB (profileMatchingParameter z)) A
  change deriv V r ≤ 20/(m : ℝ)+(w r)^2*deriv A r/A r
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans (by norm_num) (radialShootingIndex_large n z))
  have hm0 : (0 : ℝ) < m := by linarith
  have hc := (radialShootingInnerData n (profileMatchingParameter z)).hc
  rw [radialShootingInner_c_eq] at hc
  have hqlo := (radialVelocityRatio_bounds c innerBoundaryRadius hc A
    (radialMatchedProfile_differentiable n z hX hz).continuous.norm
    (fun t ht => (radialMatchedAmplitude_inner_bounds n z t ht).1) r ⟨hr.1.le,hr.2⟩).1
  have hqhi := radialMatchedPressureRatio_bound n z hX hz r ⟨hr.1.le,hr.2⟩ hP
  have hqhi' : q ≤ 1/2+3*(1/(m : ℝ))/4 := by
    calc
      q ≤ 1/2+3/(4*(m : ℝ)) := hqhi
      _ = _ := by field_simp [hm0.ne']
  have ha1 : 1/(m : ℝ) ≤ 1 := (div_le_iff₀ hm0).2 (by linarith)
  have hpoly : 1/8-c/2*q+11/2*q^2 ≤ 6/(m : ℝ) := by
    rw [show c=6-1/(m : ℝ) from radialShootingC_eq n z]
    convert radial_pressure_potential_polynomial (1/(m : ℝ)) q (by positivity) ha1 hqlo hqhi' using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hwr : w r/r=q := by
    dsimp only [w,radialVelocity,q]
    field_simp [hr.1.ne']
  have hd := radialMatchedPotential_hasDerivAt n z hX hz r hr.1
  change HasDerivAt V
    (r*(1/8-c/2*(w r/r)+11/2*(w r/r)^2)+(w r)^2*deriv A r/A r) r at hd
  rw [hwr] at hd
  rw [hd.deriv]
  refine add_le_add ?_ le_rfl
  calc
    r*(1/8-c/2*q+11/2*q^2) ≤ r*(6/(m : ℝ)) := mul_le_mul_of_nonneg_left hpoly hr.1.le
    _ ≤ 20/(m : ℝ) := by
      have hR : innerBoundaryRadius ≤ (10/3 : ℝ) := by
        nlinarith [innerBoundaryRadius_bounds.1,innerBoundaryRadius_bounds.2]
      rw [← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hm0).2
      nlinarith [hr.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPressureSlope
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive part of the actual inner amplitude slope is O(m⁻²). -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedInnerSlope_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    deriv (fun t => ‖radialMatchedProfile n z t‖) r ≤
      100/(((n+radialInnerShootingThreshold : ℕ) : ℝ)^2) := by
  let m := n+radialInnerShootingThreshold
  let A := fun t => ‖radialMatchedProfile n z t‖
  let c := 6-2*radialShootingA n
  let w := radialVelocity c A
  let V := radialAmplitudePotential c (radialShootingB (profileMatchingParameter z)) A
  have hm : (40 : ℝ) ≤ m := by
    exact_mod_cast (le_trans (by norm_num) (radialShootingIndex_large n z))
  by_cases hdr : deriv A r ≤ 0
  · exact hdr.trans (div_nonneg (by norm_num) (sq_nonneg _))
  have hR : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  obtain ⟨x,hx,hdx,hmax,hzero,hthird⟩ := radial_positive_slope_maximum A innerBoundaryRadius hR
    (radialMatchedAmplitude_derivative_continuousOn n z hX hz innerBoundaryRadius)
    (le_of_eq (radialMatchedAmplitude_derivative_zero n z hX hz))
    (radialMatchedAmplitude_endpoint_derivative_nonpos n z hX hz) r hr (lt_of_not_ge hdr)
  have hxI : x ∈ Icc 0 innerBoundaryRadius := ⟨hx.1.le,hx.2.le⟩
  have hAx : 0 < A x := norm_pos_iff.mpr (radialMatchedProfile_ne_zero n z hX x hx.1.le)
  have hAx1 : A x ≤ 1 := (radialMatchedAmplitude_inner_bounds n z x hxI).1.2
  have hVbounds := radialMatchedInnerPotential_bounds n z hX hz x hxI
  have hstat := radialMatchedAmplitude_stationary n z hX hz x hx.1
  change -deriv (deriv A) x-11/x*deriv A x+(A x)^(2*m)*A x=V x*A x at hstat
  rw [hzero] at hstat
  have hdrift : 0 ≤ 11/x*deriv A x := mul_nonneg (div_nonneg (by norm_num) hx.1.le) hdx.le
  have hP : (1/5 : ℝ) ≤ (A x)^(2*m) := by
    have hvlow := mul_le_mul_of_nonneg_right hVbounds.1.1 hAx.le
    apply le_of_not_gt
    intro hp
    have hpA := mul_lt_mul_of_pos_right hp hAx
    linarith
  have hs := ((radialMatchedAmplitude_contDiffOn n z hX hz) x hx.1).contDiffAt
    (Ioi_mem_nhds hx.1)
  have hs1 := hs.derivWithin (m := ∞) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hs2 := hs1.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hA : HasDerivAt A (deriv A x) x := (hs.differentiableAt (by simp)).hasDerivAt
  have hD : HasDerivAt (deriv A) 0 x := by
    have hh : HasDerivAt (deriv A) (deriv (deriv A) x) x :=
      (hs1.differentiableAt (by simp)).hasDerivAt
    rwa [hzero] at hh
  have hDD : HasDerivAt (deriv (deriv A)) (deriv (deriv (deriv A)) x) x :=
    (hs2.differentiableAt (by simp)).hasDerivAt
  have hV : HasDerivAt V (deriv V x) x :=
    (radialMatchedPotential_hasDerivAt n z hX hz x hx.1).differentiableAt.hasDerivAt
  have hEq : (fun t => -deriv (deriv A) t-11/t*deriv A t+(A t)^(2*m+1))
      =ᶠ[nhds x] (fun t => V t*A t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have he := radialMatchedAmplitude_stationary n z hX hz t ht.1
    change -deriv (deriv A) t-11/t*deriv A t+(A t)^(2*m)*A t=V t*A t at he
    simpa only [pow_add,pow_one] using he
  have hmrel := radial_amplitude_slope_max_relation m A V x (deriv A x)
    (deriv (deriv (deriv A)) x) (deriv V x) hx.1.ne' hAx.le hdx.le hthird hA hD hDD hV hEq
  have hvder := radialMatchedPressure_potential_derivative_bound n z hX hz x
    ⟨hx.1,hx.2.le⟩ hP
  have hVsum : V x+(w x)^2 ≤ 4 := by linarith [hVbounds.1.2,hVbounds.2]
  have hbound := radial_pressure_slope_bound (m : ℝ) hm (A x) (deriv A x)
    ((A x)^(2*m)) (V x) (w x) (deriv V x) hAx hAx1 hdx.le hP hVsum hmrel hvder
  exact (hmax r hr).trans hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPressureTransport
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner pressure transport has the required small relative upper bound. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedInnerPressure_transport (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    let m := n+radialInnerShootingThreshold
    let A := fun t => ‖radialMatchedProfile n z t‖
    let P := fun t => (A t)^(2*m)
    let w := radialVelocity (6-2*radialShootingA n) A
    w r*deriv (fun t => P t/radialShootingA n) r ≤ 1600*P r := by
  let m := n+radialInnerShootingThreshold
  let A := fun t => ‖radialMatchedProfile n z t‖
  let P := fun t => (A t)^(2*m)
  let w := radialVelocity (6-2*radialShootingA n) A
  change w r*deriv (fun t => P t/radialShootingA n) r ≤ 1600*P r
  by_cases hr0 : r=0
  · subst r
    rw [show w 0=0 from radialVelocity_origin _ _,zero_mul]
    exact mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg _) _)
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hmN : 0 < m := lt_of_lt_of_le (by norm_num) (radialShootingIndex_large n z)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hmN
  have hA := ((radialMatchedAmplitude_contDiffOn n z hX hz) r hrp).contDiffAt
    (Ioi_mem_nhds hrp)
  have hdA : HasDerivAt A (deriv A r) r := (hA.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).hasDerivAt
  have hAr : 0 < A r := norm_pos_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.1)
  have hArlo := (radialMatchedAmplitude_inner_bounds n z r hr).1.1
  have hc := (radialShootingInnerData n (profileMatchingParameter z)).hc
  rw [radialShootingInner_c_eq] at hc
  have hq := radialVelocityRatio_bounds (6-2*radialShootingA n) innerBoundaryRadius hc A
    (radialMatchedProfile_differentiable n z hX hz).continuous.norm
    (fun t ht => (radialMatchedAmplitude_inner_bounds n z t ht).1) r hr
  have hw0 : 0 ≤ w r := mul_nonneg hr.1 (by linarith [hq.1])
  have hw2 := (radialMatchedInnerPotential_bounds n z hX hz r hr).2
  have hwA : w r/A r ≤ 4 := by
    apply (div_le_iff₀ hAr).2
    change (w r)^2 ≤ 3 at hw2
    change (999/1000 : ℝ) ≤ A r at hArlo
    have hwu : w r ≤ 2 := by nlinarith
    linarith
  have hP0 : 0 ≤ P r := pow_nonneg hAr.le _
  have hpower : (A r)^(2*m-1)=P r/A r := by
    apply (eq_div_iff hAr.ne').2
    change (A r)^(2*m-1)*A r=(A r)^(2*m)
    rw [← pow_succ]
    congr 1
    omega
  have hdP := (hdA.pow (2*m)).div_const (radialShootingA n)
  change HasDerivAt (fun t => P t/radialShootingA n) _ r at hdP
  have hdPeq : deriv (fun t => P t/radialShootingA n) r=
      4*(m : ℝ)^2*(P r/A r)*deriv A r := by
    rw [hdP.deriv,hpower]
    simp only [radialShootingA,Nat.cast_mul,Nat.cast_ofNat]
    change ((2*(m : ℝ))*(P r/A r)*deriv A r)/(1/(2*(m : ℝ)))=_
    field_simp
    ring
  rw [hdPeq]
  have hs := radialMatchedInnerSlope_bound n z hX hz r hr
  have hcoef : 0 ≤ 4*(m : ℝ)^2*(w r/A r)*P r := by positivity
  calc
    w r*(4*(m : ℝ)^2*(P r/A r)*deriv A r)=
        (4*(m : ℝ)^2*(w r/A r)*P r)*deriv A r := by ring
    _ ≤ (4*(m : ℝ)^2*(w r/A r)*P r)*(100/(m : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs hcoef
    _ = 400*(w r/A r)*P r := by field_simp [hm.ne'] <;> ring
    _ ≤ 1600*P r := by nlinarith [mul_le_mul_of_nonneg_right hwA hP0]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformAnnulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed upper and lower annulus bounds for the full compact outgoing family. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShooting_uniform_annulus :
    ∃ κ ρ : ℝ, 0 < κ ∧ ρ < 1 ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ t : ℝ, Real.log innerBoundaryRadius ≤ t →
        κ ≤ ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ∧
        ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ≤ ρ := by
  classical
  by_contra h
  let ε : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε] <;> positivity
  have hf (k N : ℕ) : ∃ n, N ≤ n ∧ ∃ z : ProfileMatchingBall, ∃ t : ℝ,
      Real.log innerBoundaryRadius ≤ t ∧
      ¬ (ε k ≤ ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ∧
        ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ≤ 1-ε k) := by
    by_contra hh
    apply h
    refine ⟨ε k,1-ε k,hε k,by linarith [hε k],eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn z t ht
    by_contra hb
    exact hh ⟨n,hn,z,t,ht,hb⟩
  choose f hf z t ht hbad using hf
  let a : ℕ → ℕ := Nat.rec 0 (fun i b => f i b+1)
  let s : ℕ → ℕ := fun i => f i (a i)
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    have hh := hf (i+1) (a (i+1))
    change f i (a i) < f (i+1) (a (i+1))
    have ha : a (i+1)=f i (a i)+1 := rfl
    exact (show f i (a i) < a (i+1) by rw [ha]; omega).trans_le hh)
  obtain ⟨z₀,σ,hσ,hz⟩ := CompactSpace.tendsto_subseq (fun i => z i (a i))
  have hν := radialShootingNu_subsequence_tendsto (s ∘ σ) (hs.comp hσ)
    (fun i => z (σ i) (a (σ i))) z₀ hz
  have hm := continuous_radialShootingM.continuousAt.tendsto.comp hz
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hconv := (radialExteriorCanonical_H_limit_subsequence (s ∘ σ) (hs.comp hσ)
    (fun i => radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (fun i => radialShootingM (z (σ i) (a (σ i))))
    (radialShootingQ z₀) (radialShootingM z₀) (by simp [radialShootingQ])
    hν hm δ ρ (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  have hεlim : Tendsto (fun i => ε (σ i)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have he1 := hεlim.eventually (gt_mem_nhds (show (0 : ℝ)<δ/2 by positivity))
  have he2 := hεlim.eventually (gt_mem_nhds (show (0 : ℝ)<1-ρ by linarith))
  have hu := (Metric.tendstoUniformlyOn_iff.mp hconv) (δ/2) (by positivity)
  obtain ⟨i,hi1,hi2,hiu⟩ := (he1.and (he2.and hu)).exists
  let ti := t (σ i) (a (σ i))
  let F := radialExteriorCanonical (radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (s (σ i)) (radialShootingM (z (σ i) (a (σ i)))) (Real.log innerBoundaryRadius) ti
  let F₀ := radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀) ti
  have hti : Real.log innerBoundaryRadius ≤ ti := ht (σ i) (a (σ i))
  have hdist : dist F₀ F < δ/2 := hiu ti hti
  have hnorm : |‖F₀.1‖-‖F.1‖| ≤ dist F₀ F := by
    calc
      _ ≤ ‖F₀.1-F.1‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖F₀-F‖ := norm_fst_le (F₀-F)
      _ = dist F₀ F := (dist_eq_norm _ _).symm
  have hu0 := hupper ti hti
  have hl0 := hlower ti hti
  have hn := abs_le.mp hnorm
  apply hbad (σ i) (a (σ i))
  change ε (σ i) ≤ ‖F.1‖ ∧ ‖F.1‖ ≤ 1-ε (σ i)
  change ‖F₀.1‖+2*δ ≤ ρ at hu0
  change δ < ‖F₀.1‖ at hl0
  constructor <;> linarith [hn.1,hn.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformExteriorPressure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual exterior pressure is uniformly small after multiplication by r². -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, innerBoundaryRadius < r →
      r^2*(‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n) < ε := by
  obtain ⟨κ,ρ,_hκ,hρ,hann⟩ := radialShooting_uniform_annulus
  let q := max ρ 0
  have hq : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt hρ (by norm_num)
  have hq2 : q^2 < 1 := by nlinarith
  let N := fun n : ℕ => n+radialInnerShootingThreshold
  have hN : StrictMono N := fun _ _ hij => Nat.add_lt_add_right hij _
  have hdecay : Tendsto (fun n => 2*((N n : ℝ)*(q^2)^(N n))) atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_self_mul_const_pow_of_lt_one (sq_nonneg q) hq2).comp
        hN.tendsto_atTop).const_mul 2
  filter_upwards [hN.tendsto_atTop.eventually hann,
    hdecay.eventually (gt_mem_nhds hε)] with n hn he z r hr
  let Z := radialExteriorCanonical (radialShootingNu (N n) z) (N n) (radialShootingM z)
    (Real.log innerBoundaryRadius)
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hF : ‖(Z (Real.log r)).1‖ ≤ q :=
    (hn z (Real.log r) (Real.log_le_log
      (by linarith [innerBoundaryRadius_bounds.1]) hr.le)).2.trans (le_max_left _ _)
  rw [radialMatched_exterior_pressure n z r hr]
  calc
    _ ≤ 2*(N n : ℝ)*q^(2*N n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF _) (by positivity)
    _ = 2*((N n : ℝ)*(q^2)^(N n)) := by rw [pow_mul]; ring
    _ < ε := he

theorem radialMatched_global_pressure_bound :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, 0 ≤ r →
      ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) ≤ 1 := by
  filter_upwards [radialMatched_exterior_pressure_small 1 (by norm_num)] with n hn z r hr
  by_cases hi : r ≤ innerBoundaryRadius
  · exact ((radialMatchedAmplitude_inner_bounds n z r ⟨hr,hi⟩).2).trans (by norm_num)
  · have hrb : innerBoundaryRadius < r := lt_of_not_ge hi
    have hb := hn z r hrb
    have ha := radialShootingA_bounds n (profileMatchingParameter z)
    have hq : 0 ≤ ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n := div_nonneg (by positivity) ha.1.le
    have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
    have hq1 : ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n < 1 := by nlinarith
    exact ((div_lt_one ha.1).mp hq1).le.trans ha.2.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform bound for the full outgoing value/velocity jet. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialFreeSlowJet_bounded (q m : ℂ) (hq : -1 < q.re) (L : ℝ) :
    ∃ B : ℝ, ∀ t : ℝ, L ≤ t → ‖radialFreeSlowJet q m t‖ ≤ B := by
  have hc : Continuous (radialFreeSlowJet q m) :=
    (show Differentiable ℝ (radialFreeSlowJet q m) from
      fun t => (radialFreeSlowJet_hasDerivAt q m hq t).differentiableAt).continuous
  have he := (radialFreeSlowJet_tendsto q m hq).norm.eventually
    (gt_mem_nhds (show ‖(m,(0 : ℂ))‖ < ‖(m,(0 : ℂ))‖+1 by linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm.continuousOn
  refine ⟨max B (‖(m,(0 : ℂ))‖+1),fun t ht => ?_⟩
  by_cases h : t ≤ T
  · exact (hB ⟨t,⟨ht,h⟩,rfl⟩).trans (le_max_left _ _)
  · exact (hT t (le_of_lt (lt_of_not_ge h))).le.trans (le_max_right _ _)

theorem radialShooting_uniform_jet_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ t : ℝ, Real.log innerBoundaryRadius ≤ t →
        ‖radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t‖ ≤ B := by
  classical
  by_contra h
  have hf (k N : ℕ) : ∃ n, N ≤ n ∧ ∃ z : ProfileMatchingBall, ∃ t : ℝ,
      Real.log innerBoundaryRadius ≤ t ∧
      (k : ℝ)+1 < ‖radialExteriorCanonical (radialShootingNu n z) n
        (radialShootingM z) (Real.log innerBoundaryRadius) t‖ := by
    by_contra hh
    apply h
    refine ⟨(k : ℝ)+1,by positivity,eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn z t ht
    exact le_of_not_gt (fun hb => hh ⟨n,hn,z,t,ht,hb⟩)
  choose f hf z t ht hbad using hf
  let a : ℕ → ℕ := Nat.rec 0 (fun i b => f i b+1)
  let s : ℕ → ℕ := fun i => f i (a i)
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    have hh := hf (i+1) (a (i+1))
    change f i (a i) < f (i+1) (a (i+1))
    have ha : a (i+1)=f i (a i)+1 := rfl
    exact (show f i (a i) < a (i+1) by rw [ha]; omega).trans_le hh)
  obtain ⟨z₀,σ,hσ,hz⟩ := CompactSpace.tendsto_subseq (fun i => z i (a i))
  have hν := radialShootingNu_subsequence_tendsto (s ∘ σ) (hs.comp hσ)
    (fun i => z (σ i) (a (σ i))) z₀ hz
  have hm := continuous_radialShootingM.continuousAt.tendsto.comp hz
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hconv := (radialExteriorCanonical_H_limit_subsequence (s ∘ σ) (hs.comp hσ)
    (fun i => radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (fun i => radialShootingM (z (σ i) (a (σ i))))
    (radialShootingQ z₀) (radialShootingM z₀) (by simp [radialShootingQ])
    hν hm δ ρ (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  obtain ⟨B,hB⟩ := radialFreeSlowJet_bounded (radialShootingQ z₀)
    (radialShootingM z₀) (by simp [radialShootingQ]) (Real.log innerBoundaryRadius)
  have hlarge := ((tendsto_natCast_atTop_atTop : Tendsto (fun i : ℕ => (i : ℝ))
    atTop atTop).comp hσ.tendsto_atTop).eventually (eventually_gt_atTop B)
  have hu := (Metric.tendstoUniformlyOn_iff.mp hconv) 1 (by norm_num)
  obtain ⟨i,hi,hiu⟩ := (hlarge.and hu).exists
  let ti := t (σ i) (a (σ i))
  let F := radialExteriorCanonical (radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (s (σ i)) (radialShootingM (z (σ i) (a (σ i)))) (Real.log innerBoundaryRadius) ti
  let F₀ := radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀) ti
  have hti : Real.log innerBoundaryRadius ≤ ti := ht (σ i) (a (σ i))
  have hdist : ‖F-F₀‖ < 1 := by
    have hh : dist F₀ F < 1 := hiu ti hti
    simpa only [dist_eq_norm,norm_sub_rev] using hh
  have hn : ‖F‖ ≤ ‖F-F₀‖+‖F₀‖ := by
    calc
      ‖F‖ = ‖(F-F₀)+F₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖F-F₀‖+‖F₀‖ := norm_add_le _ _
  have hb : ‖F₀‖ ≤ B := hB ti hti
  have hbad' : (σ i : ℝ)+1 < ‖F‖ := hbad (σ i) (a (σ i))
  change B < (σ i : ℝ) at hi
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPressureTransport
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform smallness of the exterior pressure transported by the actual velocity. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure_transport_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ r : ℝ, innerBoundaryRadius < r →
        r^2*|radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖) r*
          deriv (fun t => ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/
            radialShootingA n) r| < ε := by
  obtain ⟨κ,ρ,hκ,hρ,hann⟩ := radialShooting_uniform_annulus
  obtain ⟨B,hB,hjet⟩ := radialShooting_uniform_jet_bound
  let C := B/κ
  let K := 3+2*C
  let q := max ρ 0
  have hC : 0 ≤ C := div_nonneg hB.le hκ.le
  have hK : 0 < K := by dsimp [K] <;> linarith
  have hC1 : 0 ≤ 1+C := add_nonneg zero_le_one hC
  have hq : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt hρ (by norm_num)
  have hq2 : q^2 < 1 := by nlinarith
  let N := fun n : ℕ => n+radialInnerShootingThreshold
  have hN : StrictMono N := fun _ _ hij => Nat.add_lt_add_right hij _
  have hdecay : Tendsto (fun n => 4*K*(1+C)*((N n : ℝ)^2*(q^2)^(N n)))
      atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (sq_nonneg q) hq2).comp
        hN.tendsto_atTop).const_mul (4*K*(1+C))
  filter_upwards [hN.tendsto_atTop.eventually hann,hN.tendsto_atTop.eventually hjet,
    hdecay.eventually (gt_mem_nhds hε)] with n hn hj he z hX hz r hr
  let m := N n
  let ν := radialShootingNu m z
  let Z := radialExteriorCanonical ν m (radialShootingM z) (Real.log innerBoundaryRadius)
  let ξ := (Z (Real.log r)).2/(Z (Real.log r)).1
  let P := fun t => ‖radialMatchedProfile n z t‖^(2*m)/radialShootingA n
  let w := radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖)
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
  have hm : (1 : ℝ) ≤ m := by
    exact_mod_cast (le_trans (by norm_num) (radialShootingIndex_large n z))
  have hlog : Real.log innerBoundaryRadius ≤ Real.log r :=
    Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr.le
  have hf := hn z (Real.log r) hlog
  have hZ : ‖Z (Real.log r)‖ ≤ B := hj z (Real.log r) hlog
  have hξ : ‖ξ‖ ≤ C := by
    rw [show ξ=(Z (Real.log r)).2/(Z (Real.log r)).1 from rfl,norm_div]
    exact div_le_div₀ hB.le ((norm_snd_le _).trans hZ) hκ hf.1
  have hξre : |ξ.re| ≤ C := (Complex.abs_re_le_norm ξ).trans hξ
  have hξim : |ξ.im| ≤ C := (Complex.abs_im_le_norm ξ).trans hξ
  have hνim : |ν.im| ≤ 1 := by
    have hg := (radialShooting_geometry (profileMatchingParameter z)).1
    have hν : ν.im=2*radialShootingB (profileMatchingParameter z) := by
      simp [ν,radialShootingNu,radialShootingQ,Complex.mul_im,Complex.mul_re]
    rw [hν,abs_of_nonneg (by linarith [hg.1])]
    linarith [hg.2]
  have hsum : |ν.im+ξ.im| ≤ 1+C :=
    (abs_add_le _ _).trans (add_le_add hνim hξim)
  have hquot0 : 0 ≤ 2/r^2 := div_nonneg (by norm_num) (sq_nonneg r)
  have hquot : 2/r^2 ≤ (2 : ℝ) := (div_le_iff₀ (sq_pos_of_pos hrp)).mpr (by nlinarith)
  have hm0 : 0 ≤ 2*(m : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hvel : |w r/r| ≤ K := by
    rw [radialMatchedVelocity_logarithmic n z hX hz r hr]
    calc
      |1/2+2/r^2*(ν.im+ξ.im)| ≤ |(1/2 : ℝ)|+|2/r^2*(ν.im+ξ.im)| := abs_add_le _ _
      _ = 1/2+(2/r^2)*|ν.im+ξ.im| := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ (1/2 : ℝ) by norm_num),abs_of_nonneg hquot0]
      _ ≤ 1/2+(2/r^2)*(1+C) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsum hquot0)
      _ ≤ 1/2+2*(1+C) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hquot hC1)
      _ ≤ K := by dsimp [K] <;> linarith
  have hfac : |-2+2*(m : ℝ)*ξ.re| ≤ 2*(m : ℝ)*(1+C) := by
    calc
      |-2+2*(m : ℝ)*ξ.re| ≤ |(-2 : ℝ)|+|2*(m : ℝ)*ξ.re| := abs_add_le _ _
      _ = 2+2*(m : ℝ)*|ξ.re| := by rw [abs_mul,abs_of_nonneg hm0]; norm_num
      _ ≤ 2+2*(m : ℝ)*C := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hξre hm0)
      _ ≤ 2*(m : ℝ)*(1+C) := by nlinarith
  have hP : 0 ≤ P r := div_nonneg (by positivity)
    (radialShootingA_bounds n (profileMatchingParameter z)).1.le
  have hPb : r^2*P r ≤ 2*(m : ℝ)*q^(2*m) := by
    rw [radialMatched_exterior_pressure n z r hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hf.2.trans (le_max_left _ _)) _) (by positivity)
  have hd : r*deriv P r=P r*(-2+2*(m : ℝ)*ξ.re) :=
    radialMatched_exterior_pressure_derivative n z hX hz r hr
  have hdw : w r*deriv P r=(w r/r)*P r*(-2+2*(m : ℝ)*ξ.re) := by
    calc
      w r*deriv P r=(w r/r)*(r*deriv P r) := by field_simp [hrp.ne']
      _ = (w r/r)*P r*(-2+2*(m : ℝ)*ξ.re) := by rw [hd]; ring
  change r^2*|w r*deriv P r| < ε
  rw [hdw,abs_mul,abs_mul,abs_of_nonneg hP]
  calc
    r^2*(|w r/r| * P r*|-2+2*(m : ℝ)*ξ.re|) ≤
        r^2*(K*P r*(2*(m : ℝ)*(1+C))) := by gcongr
    _ = (r^2*P r)*K*(2*(m : ℝ)*(1+C)) := by ring
    _ ≤ (2*(m : ℝ)*q^(2*m))*K*(2*(m : ℝ)*(1+C)) := by gcongr
    _ = 4*K*(1+C)*((m : ℝ)^2*(q^2)^m) := by rw [pow_mul]; ring
    _ < ε := he

theorem radialMatched_global_pressure_transport_bound :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ r : ℝ, 0 ≤ r →
        radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖) r*
          deriv (fun t => ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/
            radialShootingA n) r ≤ 1600 := by
  filter_upwards [radialMatched_exterior_pressure_transport_small 1 (by norm_num)]
    with n hn z hX hz r hr
  by_cases hi : r ≤ innerBoundaryRadius
  · have hd := radialMatchedInnerPressure_transport n z hX hz r ⟨hr,hi⟩
    have hp := (radialMatchedAmplitude_inner_bounds n z r ⟨hr,hi⟩).2
    exact hd.trans (by nlinarith)
  · have hlarge := hn z hX hz r (lt_of_not_ge hi)
    have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
    have ha := abs_nonneg (radialVelocity (6-2*radialShootingA n)
      (fun t => ‖radialMatchedProfile n z t‖) r*
      deriv (fun t => ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n) r)
    have hh := le_abs_self (radialVelocity (6-2*radialShootingA n)
      (fun t => ‖radialMatchedProfile n z t‖) r*
      deriv (fun t => ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n) r)
    nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureSmallness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform smallness of the transported pressure in the form used by Hardy's inequality. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingA_tendsto_zero :
    Tendsto radialShootingA atTop (nhds 0) := by
  have hs : Tendsto (fun n : ℕ => n+radialInnerShootingThreshold) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have hh := ((tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (nhds 0)).comp hs).div_const 2
  have he : radialShootingA=(fun n : ℕ => (1/((n+radialInnerShootingThreshold : ℕ) : ℝ))/2) := by
    funext n
    unfold radialShootingA
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  simpa only [Function.comp_def,zero_div] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFluxLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The transport coefficient converges by its mass-average identity, including
the origin; no derivative convergence across the pressure layer is used. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeightedFlux_average_nonneg (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialWeightedFlux (radialMatchedProfile n z) r=
      (6-2*radialShootingA n)*(r*
        radialAverage (fun t => ‖radialMatchedProfile n z t‖^2) r) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hd := radialMatchedProfile_deriv_eq_inner n z 0
      (show 0 < innerBoundaryRadius by linarith [innerBoundaryRadius_bounds.1])
    rw [radialShootingInner_derivative_zero] at hd
    simp [radialWeightedFlux,hd]
  · simpa only [Complex.sq_norm,mul_assoc] using
      radialMatchedWeightedFlux_average n z hX hm r hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar integrands of the completed weighted harmonic form. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicValue_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] f :=
  spectralRadialSmoothValue_ae R f

theorem spectralHarmonicDerivative_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] deriv f := by
  have h := spectralRadialSmoothValue_ae R (SchwartzMap.derivCLM ℂ ℂ f)
  change spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f)
    =ᵐ[radialPressureMeasure R] deriv (f : ℝ → ℂ)
  filter_upwards [h] with r hr
  exact hr.trans (SchwartzMap.derivCLM_apply ℂ f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the pressure and its transport, including the regular origin. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexNormSq_hasDerivAt (Q : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) :
    HasDerivAt (fun t => Complex.normSq (Q t)) (2*(star (Q r)*deriv Q r).re) r := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [Complex.normSq_apply,Complex.mul_re]
  · simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring

theorem radialPressure_hasDerivAt (m : ℕ) (a : ℝ) (Q : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) :
    HasDerivAt (fun t => ‖Q t‖^(2*m)/a)
      ((2*(m : ℝ)*Complex.normSq (Q r)^(m-1)*(star (Q r)*deriv Q r).re)/a) r := by
  have h := ((radialComplexNormSq_hasDerivAt Q r hQ).pow m).div_const a
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [Pi.pow_apply,pow_mul,Complex.sq_norm]
  · ring

theorem radialPressure_deriv_continuousOn (m : ℕ) (a R : ℝ) (Q : ℝ → ℂ)
    (hQ : ContinuousOn Q (Icc 0 R)) (hD : ContinuousOn (deriv Q) (Icc 0 R))
    (hd : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ Q r) :
    ContinuousOn (deriv (fun t => ‖Q t‖^(2*m)/a)) (Icc 0 R) := by
  have hN : ContinuousOn (fun r => Complex.normSq (Q r)) (Icc 0 R) :=
    Complex.continuous_normSq.comp_continuousOn hQ
  have hP : ContinuousOn (fun r => (star (Q r)*deriv Q r).re) (Icc 0 R) :=
    Complex.continuous_re.comp_continuousOn (hQ.star.mul hD)
  have hc := (((hN.pow (m-1)).const_mul (2*(m : ℝ))).mul hP).div_const a
  apply hc.congr
  intro r hr
  exact (radialPressure_hasDerivAt m a Q r (hd r hr)).deriv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMassDivergence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact radial divergence identity for the true mass density and velocity. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMassFlux_eq (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialMassFlux n z r=r^11*radialWeightedFlux (radialMatchedProfile n z) r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialMassFlux,radialMassDensity]
  · have hN := (Complex.normSq_pos.mpr (radialMatchedProfile_ne_zero n z hX r hp.le)).ne'
    unfold radialMassFlux radialMassDensity
    rw [← radialMatchedVelocity_formula n z hX hz r hp,Complex.sq_norm]
    unfold radialWeightedFlux
    field_simp

theorem radialMassFlux_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialMassFlux n z)
      ((6-2*radialShootingA n)*radialMassDensity n z r) r := by
  have hf := radialMatchedWeightedFlux_hasDerivAt n z hX hz r hr
  have h := ((hasDerivAt_id r).pow 11).mul hf
  have hh : HasDerivAt (fun t => t^11*radialWeightedFlux (radialMatchedProfile n z) t)
      ((6-2*radialShootingA n)*radialMassDensity n z r) r := by
    apply h.congr_deriv
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
    unfold radialMassDensity
    rw [Complex.sq_norm]
    field_simp [hr.ne']
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact radialMassFlux_eq n z hX hz t ht.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralC1SchwartzApprox
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Approximation of a C1 radial function and its derivative on a fixed ball. -/

open Set Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology
namespace DefocusingNLS

theorem spectralSmoothPrimitive (c : ℂ) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
    let P := fun r => c+∫ x in (0 : ℝ)..r, g x
    ContDiff ℝ ∞ P ∧ ∀ r, deriv P r=g r := by
  intro P
  have hd (r : ℝ) : HasDerivAt P (g r) r := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable 0 r)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuous.continuousAt).const_add c
  have he : deriv P=g := funext (fun r => (hd r).deriv)
  exact ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun r => (hd r).differentiableAt,by simpa only [he] using hg⟩,fun r => (hd r).deriv⟩

theorem spectralPrimitiveApprox_bound (f g : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (R ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ r ∈ Icc 0 R, ‖g r-deriv f r‖ ≤ ε) (r : ℝ) (hr : r ∈ Icc 0 R) :
    ‖(f 0+∫ x in (0 : ℝ)..r, g x)-f r‖ ≤ ε*R := by
  have hi : (f 0+∫ x in (0 : ℝ)..r, g x)-f r=
      ∫ x in (0 : ℝ)..r, (g x-deriv f x) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable 0 r)
      (hf.continuous_deriv_one.intervalIntegrable 0 r),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
        (hf.continuous_deriv_one.intervalIntegrable 0 r)]
    abel
  rw [hi]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)).trans
    (show ε*|r-0| ≤ ε*R by rw [sub_zero,abs_of_nonneg hr.1]; exact mul_le_mul_of_nonneg_left hr.2 hε)
  rw [uIoc_of_le hr.1] at hx
  exact he x ⟨hx.1.le,hx.2.trans hr.2⟩

theorem spectralContinuous_smoothApprox (f : ℝ → ℂ) (hf : Continuous f)
    (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ r ∈ Icc 0 R, ‖g r-f r‖ ≤ ε := by
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := R+1
      rOut := R+2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℂ := fun x => (φ x : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp φ.continuous
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  let F : ℝ → ℂ := fun x => ψ x*f x
  have hFc : Continuous F := hψ.mul hf
  have hFs : HasCompactSupport F := hψc.mul_right
  obtain ⟨g,hg,he⟩ := (hFs.uniformContinuous_of_continuous hFc).exists_contDiff_dist_le hε
  refine ⟨g,hg,fun r hr => ?_⟩
  have hφ : φ r=1 := by
    apply φ.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1]
      using (show r ≤ φ.rIn by change r ≤ R+1; linarith [hr.2])
  simpa only [dist_eq_norm,F,ψ,hφ,Complex.ofReal_one,one_mul] using (he r).le

theorem spectralSmooth_schwartzLocalize (P : ℝ → ℂ) (hP : ContDiff ℝ ∞ P)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ S : 𝓢(ℝ,ℂ), ∀ r ∈ Icc 0 R, S r=P r ∧ deriv S r=deriv P r := by
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := R+1
      rOut := R+2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let ψ : ℝ → ℂ := fun x => (φ x : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_left (g := Complex.ofReal) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  let S : 𝓢(ℝ,ℂ) := (hψc.mul_right (f' := P)).toSchwartzMap (hψ.mul hP)
  refine ⟨S,fun r hr => ?_⟩
  have hb : r ∈ Metric.ball (0 : ℝ) φ.rIn := by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1]
      using (show r < φ.rIn by change r < R+1; linarith [hr.2])
  have he : (S : ℝ → ℂ) =ᶠ[𝓝 r] P := by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hb] with t ht
    change (φ t : ℂ)*P t=P t
    simp only [ht,Pi.one_apply,Complex.ofReal_one,one_mul]
  exact ⟨he.self_of_nhds,he.deriv_eq⟩

theorem spectralC1SchwartzApprox (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ S : 𝓢(ℝ,ℂ), ∀ r ∈ Icc 0 R,
      ‖S r-f r‖ ≤ ε*R ∧ ‖deriv S r-deriv f r‖ ≤ ε := by
  obtain ⟨g,hg,he⟩ := spectralContinuous_smoothApprox (deriv f) hf.continuous_deriv_one R ε hR hε
  let P := fun r => f 0+∫ x in (0 : ℝ)..r, g x
  obtain ⟨hP,hPd⟩ := spectralSmoothPrimitive (f 0) g hg
  obtain ⟨S,hS⟩ := spectralSmooth_schwartzLocalize P hP R hR
  refine ⟨S,fun r hr => ⟨?_,?_⟩⟩
  · rw [(hS r hr).1]
    exact spectralPrimitiveApprox_bound f g hf hg.continuous R ε hε.le he r hr
  · rw [(hS r hr).2,hPd r]
    exact he r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSmoothHarmonicBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform C1 control on the ball bounds the completed harmonic energy. -/

open Set MeasureTheory
open scoped SchwartzMap ENNReal
namespace DefocusingNLS

theorem spectralHarmonicNorm_le_sum (ell : ℕ) (R : ℝ)
    (u : SpectralHarmonicEnergy ell R) :
    ‖u‖ ≤ ‖spectralHarmonicValue ell R u‖+‖spectralHarmonicDerivative ell R u‖+
      ‖spectralHarmonicAngularValue ell R u‖ := by
  have he := spectralHarmonicEnergy_norm_sq ell R u
  rw [spectralRadialEnergy_norm_sq] at he
  change ‖u‖^2=‖spectralHarmonicValue ell R u‖^2+
    ‖spectralHarmonicDerivative ell R u‖^2+‖spectralHarmonicAngularValue ell R u‖^2 at he
  have hv := norm_nonneg (spectralHarmonicValue ell R u)
  have hd := norm_nonneg (spectralHarmonicDerivative ell R u)
  have ha := norm_nonneg (spectralHarmonicAngularValue ell R u)
  nlinarith [norm_nonneg u,mul_nonneg hv hd,mul_nonneg hv ha,mul_nonneg hd ha]

theorem spectralSmoothHarmonic_uniform_bound (ell : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : 𝓢(ℝ,ℂ)) (d : ℝ), 0 ≤ d →
      (∀ r ∈ Icc 0 R, ‖f r‖ ≤ d) → (∀ r ∈ Icc 0 R, ‖deriv f r‖ ≤ d) →
      ‖spectralHarmonicSmoothEmbedding ell R f‖ ≤ C*d := by
  let c : ℝ := (measureUnivNNReal (radialPressureMeasure R) : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  let a : ℝ := (measureUnivNNReal (spectralAngularMeasure R) : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  let k : ℝ := ‖(Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)‖
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hk : 0 ≤ k := norm_nonneg _
  refine ⟨2*c+k*a+1,by positivity,fun f d hd hf hdf => ?_⟩
  let u := spectralHarmonicSmoothEmbedding ell R f
  have hV : ‖spectralHarmonicValue ell R u‖ ≤ c*d := by
    apply Lp.norm_le_of_ae_bound hd
    filter_upwards [spectralHarmonicValue_smooth_ae ell R f,
      radialPressureMeasure_ae_positive R] with r hr hp
    rw [hr]
    exact hf r ⟨hp.1.le,hp.2⟩
  have hD : ‖spectralHarmonicDerivative ell R u‖ ≤ c*d := by
    apply Lp.norm_le_of_ae_bound hd
    filter_upwards [spectralHarmonicDerivative_smooth_ae ell R f,
      radialPressureMeasure_ae_positive R] with r hr hp
    rw [hr]
    exact hdf r ⟨hp.1.le,hp.2⟩
  have hA : ‖spectralSmoothAngularValue R f‖ ≤ a*d := by
    apply Lp.norm_le_of_ae_bound hd
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (spectralAngularMeasure R) ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f),
      (spectralAngularMeasure_absolutelyContinuous R).ae_le (radialPressureMeasure_ae_positive R)]
      with r hr hp
    change spectralSmoothAngularValue R f r=f r at hr
    rw [hr]
    exact hf r ⟨hp.1.le,hp.2⟩
  have hG : ‖spectralHarmonicAngularValue ell R u‖ ≤ k*(a*d) := by
    rw [spectralHarmonicAngularValue_smooth,norm_smul]
    exact mul_le_mul_of_nonneg_left hA hk
  apply (spectralHarmonicNorm_le_sum ell R u).trans
  calc
    _ ≤ c*d+c*d+k*(a*d) := add_le_add (add_le_add hV hD) hG
    _ ≤ (2*c+k*a+1)*d := by nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralC1HarmonicMembership
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical C1 radial data define actual vectors in the harmonic completion. -/

open Set Filter Topology MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralC1HarmonicJet (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    ∃ u : SpectralHarmonicEnergy ell R,
      (∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r) ∧
      spectralHarmonicDerivative ell R u =ᵐ[radialPressureMeasure R] deriv f := by
  let e := fun n : ℕ => 1/((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp only [e] <;> positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hS (n : ℕ) := spectralC1SchwartzApprox f hf R (e n) hR.le (he n)
  choose S hS using hS
  obtain ⟨C,hC,hbound⟩ := spectralSmoothHarmonic_uniform_bound ell R
  let u := fun n => spectralHarmonicSmoothEmbedding ell R (S n)
  have hdiff (n m : ℕ) : ‖u n-u m‖ ≤ C*(R+1)*(e n+e m) := by
    have hsum : 0 ≤ e n+e m := add_nonneg (he n).le (he m).le
    have hv (r : ℝ) (hr : r ∈ Icc 0 R) : ‖(S n-S m) r‖ ≤ (R+1)*(e n+e m) := by
      change ‖S n r-S m r‖ ≤ _
      calc
        _ = ‖(S n r-f r)-(S m r-f r)‖ := by congr 1; abel
        _ ≤ ‖S n r-f r‖+‖S m r-f r‖ := norm_sub_le _ _
        _ ≤ e n*R+e m*R := add_le_add (hS n r hr).1 (hS m r hr).1
        _ ≤ (R+1)*(e n+e m) := by nlinarith
    have hd (r : ℝ) (hr : r ∈ Icc 0 R) :
        ‖deriv (S n-S m) r‖ ≤ (R+1)*(e n+e m) := by
      have hdsub : deriv (S n-S m) r=deriv (S n) r-deriv (S m) r :=
        ((S n).hasDerivAt r |>.sub ((S m).hasDerivAt r)).deriv
      rw [hdsub]
      calc
        _ = ‖(deriv (S n) r-deriv f r)-(deriv (S m) r-deriv f r)‖ := by congr 1; abel
        _ ≤ ‖deriv (S n) r-deriv f r‖+‖deriv (S m) r-deriv f r‖ := norm_sub_le _ _
        _ ≤ e n+e m := add_le_add (hS n r hr).2 (hS m r hr).2
        _ ≤ (R+1)*(e n+e m) := by nlinarith [mul_nonneg hR.le hsum]
    have hb := hbound (S n-S m) ((R+1)*(e n+e m)) (by positivity) hv hd
    simpa only [map_sub,mul_assoc] using hb
  have hc : CauchySeq u := by
    apply cauchySeq_of_le_tendsto_0' (fun n => 2*C*(R+1)*e n)
    · intro n m hnm
      have hem : e m ≤ e n := by
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast Nat.add_le_add_right hnm 1
      rw [dist_eq_norm]
      exact (hdiff n m).trans (by nlinarith [mul_nonneg hC.le (by linarith : 0 ≤ R+1)])
    · simpa only [mul_zero] using he0.const_mul (2*C*(R+1))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hderiv : spectralHarmonicDerivative ell R v =ᵐ[radialPressureMeasure R] deriv f := by
    have hlim : Tendsto (fun n => spectralHarmonicDerivative ell R (u n)) atTop
        (𝓝 (spectralHarmonicDerivative ell R v)) :=
      (spectralHarmonicDerivative ell R).continuous.continuousAt.tendsto.comp hv
    obtain ⟨φ,hφ,hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hsmooth : ∀ᵐ r ∂radialPressureMeasure R, ∀ n,
        spectralHarmonicDerivative ell R (u (φ n)) r=deriv (S (φ n)) r :=
      ae_all_iff.mpr (fun n => spectralHarmonicDerivative_smooth_ae ell R (S (φ n)))
    filter_upwards [hpoint,hsmooth,radialPressureMeasure_ae_positive R] with r hp hs hr
    have hz : Tendsto (fun n => deriv (S (φ n)) r-deriv f r) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => e (φ n))
      · intro n
        exact (hS (φ n) r ⟨hr.1.le,hr.2⟩).2
      · exact he0.comp hφ.tendsto_atTop
    have hd : Tendsto (fun n => deriv (S (φ n)) r) atTop (𝓝 (deriv f r)) := by
      simpa only [sub_add_cancel,zero_add] using hz.add_const (deriv f r)
    have hp' : Tendsto (fun n => deriv (S (φ n)) r) atTop
        (𝓝 (spectralHarmonicDerivative ell R v r)) := by
      simpa only [hs] using hp
    exact tendsto_nhds_unique hp' hd
  refine ⟨v,?_,hderiv⟩
  intro r hr
  have ht : Tendsto (fun n => S n r) atTop
      (𝓝 (spectralHarmonicRepresentative ell R hR v r)) := by
    have hp := ((spectralRadialPointValue R hR r hr.1).comp
      (spectralHarmonicRadialForget ell R)).continuous.continuousAt.tendsto.comp hv
    simpa only [u,Function.comp_def,ContinuousLinearMap.comp_apply,
      spectralHarmonicRadialForget_smooth,spectralRadialPointValue_smooth R hR r hr.1 hr.2,
      spectralHarmonicRepresentative,spectralRadialRepresentative,dite_eq_left hr.1] using hp
  have hz : Tendsto (fun n => S n r-f r) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => e n*R)
    · intro n
      exact (hS n r ⟨hr.1.le,hr.2⟩).1
    · simpa only [zero_mul] using he0.mul_const R
  have hfval : Tendsto (fun n => S n r) atTop (𝓝 (f r)) := by
    simpa only [sub_add_cancel,zero_add] using hz.add_const (f r)
  exact tendsto_nhds_unique ht hfval

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeMembership
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual C1 physical channels give vectors in the weighted gauge energy space. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGaugeJet (k : ℕ) (hk : 1 ≤ k) (n ell : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R)
    (F G : ℝ → ℂ) (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G) :
    ∃ f g : ℝ → ℂ, ContDiff ℝ k f ∧ ContDiff ℝ k g ∧
      ∃ u : SpectralHarmonicPair ell R,
      (∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r) ∧
      (∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r) ∧
      (spectralHarmonicDerivative ell R u.fst =ᵐ[radialPressureMeasure R] deriv f) ∧
      (spectralHarmonicDerivative ell R u.snd =ᵐ[radialPressureMeasure R] deriv g) ∧
      (∀ r, (radialMatchedEvenProfile n z r*(f r+Complex.I*g r),
        star (radialMatchedEvenProfile n z r)*(f r-Complex.I*g r))=(F r,G r)) ∧
      ∀ r ∈ Ioc 0 R,
      spectralPhysicalValueMap (spectralPhysicalGaugePair (radialMatchedProfile n z)
        (spectralHarmonicRepresentative ell R hR u.fst)
        (spectralHarmonicRepresentative ell R hR u.snd) r)=(F r,G r) := by
  let Q := radialMatchedEvenProfile n z
  have hQ : ContDiff ℝ k Q := (radialMatchedEvenProfile_contDiff n z hX hz).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hQn (r : ℝ) : Q r ≠ 0 := radialMatchedEvenProfile_ne_zero n z hX r
  have hQs : ContDiff ℝ k (fun r => star (Q r)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hQ
  have hQsn (r : ℝ) : star (Q r) ≠ 0 := star_ne_zero.mpr (hQn r)
  let f := fun r => (1/2 : ℂ)*(F r/Q r+G r/star (Q r))
  let g := fun r => (1/(2*Complex.I) : ℂ)*(F r/Q r-G r/star (Q r))
  have hf : ContDiff ℝ k f := by
    dsimp only [f]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul
      ((hF.mul (hQ.inv hQn)).add (hG.mul (hQs.inv hQsn)))
  have hg : ContDiff ℝ k g := by
    dsimp only [g]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul
      ((hF.mul (hQ.inv hQn)).sub (hG.mul (hQs.inv hQsn)))
  have hinverse (r : ℝ) : (Q r*(f r+Complex.I*g r),
      star (Q r)*(f r-Complex.I*g r))=(F r,G r) := by
    dsimp only [f,g]
    apply Prod.ext <;> dsimp only <;> field_simp [hQn r,hQsn r,Complex.I_ne_zero] <;> ring
  obtain ⟨u,hu,hdu⟩ := spectralC1HarmonicJet ell R hR f (hf.of_le (by exact_mod_cast hk))
  obtain ⟨v,hv,hdv⟩ := spectralC1HarmonicJet ell R hR g (hg.of_le (by exact_mod_cast hk))
  let w : SpectralHarmonicPair ell R := WithLp.toLp 2 (u,v)
  refine ⟨f,g,hf,hg,w,hu,hv,hdu,hdv,hinverse,fun r hr => ?_⟩
  change spectralPhysicalValueMap (spectralPhysicalGaugePair (radialMatchedProfile n z)
    (spectralHarmonicRepresentative ell R hR u)
    (spectralHarmonicRepresentative ell R hR v) r)=(F r,G r)
  have he : Q r=radialMatchedProfile n z r := radialMatchedEvenProfile_nonneg n z r hr.1.le
  have hn : radialMatchedProfile n z r ≠ 0 := radialMatchedProfile_ne_zero n z hX r hr.1.le
  have hns : star (radialMatchedProfile n z r) ≠ 0 := star_ne_zero.mpr hn
  change (radialMatchedProfile n z r*(spectralHarmonicRepresentative ell R hR u r+
      Complex.I*spectralHarmonicRepresentative ell R hR v r),
    star (radialMatchedProfile n z r)*(spectralHarmonicRepresentative ell R hR u r-
      Complex.I*spectralHarmonicRepresentative ell R hR v r))=(F r,G r)
  rw [hu r hr,hv r hr]
  dsimp only [f,g]
  rw [he]
  apply Prod.ext <;> dsimp only <;> field_simp [hn,hns,Complex.I_ne_zero] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialProductGauge
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Product cancellation for the radial stationary-profile gauge. -/

namespace DefocusingNLS

/-- The stationary equation cancels every zeroth-order term of a radial product. -/
theorem spectralRadialProductGauge (r a b p η σ q dq ddq u du ddu : ℂ)
    (hq : q ≠ 0)
    (hstat : σ*Complex.I*(ddq+11/r*dq)-r/2*dq+
      (-a+σ*Complex.I*b)*q-σ*Complex.I*p*q=0) :
    σ*Complex.I*(ddq*u+2*dq*du+q*ddu+11/r*(dq*u+q*du)-η/r^2*(q*u))-
      r/2*(dq*u+q*du)+(-a+σ*Complex.I*b)*(q*u)-σ*Complex.I*p*(q*u)=
    q*(σ*Complex.I*(ddu+(11/r+2*dq/q)*du-η/r^2*u)-r/2*du) := by
  have hc : q*(2*dq/q)=2*dq := by field_simp
  linear_combination u*hstat-σ*Complex.I*du*hc

/-- The two circular equations split into the real-coordinate complexification.
The variables remain complex; no reality hypothesis is imposed on an eigenmode. -/
theorem spectralCircularGaugeSplit (r η lam m p qlog qbarlog f df ddf g dg ddg : ℂ)
    (hp : lam*(f+Complex.I*g)=
      Complex.I*(ddf+Complex.I*ddg+(11/r+2*qlog)*(df+Complex.I*dg)-
        η/r^2*(f+Complex.I*g))-r/2*(df+Complex.I*dg)-2*Complex.I*m*p*f)
    (hm : lam*(f-Complex.I*g)=
      -Complex.I*(ddf-Complex.I*ddg+(11/r+2*qbarlog)*(df-Complex.I*dg)-
        η/r^2*(f-Complex.I*g))-r/2*(df-Complex.I*dg)+2*Complex.I*m*p*f) :
    lam*f=-(ddg+(11/r+qlog+qbarlog)*dg-η/r^2*g)-
        (r/2-Complex.I*(qlog-qbarlog))*df ∧
    lam*g=ddf+(11/r+qlog+qbarlog)*df-η/r^2*f-
        (r/2-Complex.I*(qlog-qbarlog))*dg-2*m*p*f := by
  have hI3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq]; ring
  constructor
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) (hp+hm)/2
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq,hI3] <;> ring))
      -Complex.I*(hp-hm)/2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialGaugeCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial product jets and the exact two-channel power-polynomial cancellation. -/

namespace DefocusingNLS

 theorem spectralRadialProduct_deriv_two (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (r : ℝ) :
    deriv (deriv (fun t => f t*g t)) r=
      deriv (deriv f) r*g r+2*deriv f r*deriv g r+f r*deriv (deriv g) r := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hd : deriv (fun t => f t*g t)=fun t => deriv f t*g t+f t*deriv g t := by
    funext t
    exact ((hf1 t).hasDerivAt.mul (hg1 t).hasDerivAt).deriv
  rw [hd]
  calc
    _ = (deriv (deriv f) r*g r+deriv f r*deriv g r)+
        (deriv f r*deriv g r+f r*deriv (deriv g) r) :=
      ((hf2 r).hasDerivAt.mul (hg1 r).hasDerivAt |>.add
        ((hf1 r).hasDerivAt.mul (hg2 r).hasDerivAt)).deriv
    _ = _ := by ring

theorem spectralPowerGauge (m : ℕ) (q u v : ℂ) :
    (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(q*u)+
        ((m : ℂ)*q^(m+1)*star q^(m-1))*(star q*v)=
      ((‖q‖^(2*m) : ℝ) : ℂ)*q*(((m+1 : ℕ) : ℂ)*u+(m : ℂ)*v) := by
  rw [← oddPowerNonlinearity_eq]
  cases m with
  | zero => simp [oddPowerNonlinearity]
  | succ m =>
    simp only [oddPowerNonlinearity,Nat.succ_sub_one,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem spectralPowerGauge_conjugate (m : ℕ) (q u v : ℂ) :
    star (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(star q*v)+
        star ((m : ℂ)*q^(m+1)*star q^(m-1))*(q*u)=
      ((‖q‖^(2*m) : ℝ) : ℂ)*star q*(((m+1 : ℕ) : ℂ)*v+(m : ℂ)*u) := by
  have h := spectralPowerGauge m (star q) v u
  simp only [star_mul,star_pow,star_star,star_natCast]
  simp only [star_star,norm_star] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem spectralRadialLinearizedProduct (m : ℕ)
    (r a b η q dq ddq u du ddu v : ℂ) (hq : q ≠ 0)
    (hstat : Complex.I*(ddq+11/r*dq)-r/2*dq+(-a+Complex.I*b)*q-
      Complex.I*((‖q‖^(2*m) : ℝ) : ℂ)*q=0) :
    Complex.I*(ddq*u+2*dq*du+q*ddu+11/r*(dq*u+q*du)-η/r^2*(q*u))-
      r/2*(dq*u+q*du)+(-a+Complex.I*b)*(q*u)-Complex.I*
        ((((m+1 : ℕ) : ℂ)*q^m*star q^m)*(q*u)+
          ((m : ℂ)*q^(m+1)*star q^(m-1))*(star q*v))=
    q*(Complex.I*(ddu+(11/r+2*dq/q)*du-η/r^2*u)-r/2*du-
      Complex.I*(m : ℂ)*((‖q‖^(2*m) : ℝ) : ℂ)*(u+v)) := by
  rw [spectralPowerGauge]
  have h := spectralRadialProductGauge r a b ((‖q‖^(2*m) : ℝ) : ℂ)
    η 1 q dq ddq u du ddu hq (by simpa only [one_mul] using hstat)
  simp only [one_mul] at h
  push_cast at h ⊢
  linear_combination h

theorem spectralRadialLinearizedConjugate (m : ℕ)
    (r a b η q dq ddq u du ddu v : ℂ) (hq : star q ≠ 0)
    (hstat : -Complex.I*(ddq+11/r*dq)-r/2*dq+(-a-Complex.I*b)*star q+
      Complex.I*((‖q‖^(2*m) : ℝ) : ℂ)*star q=0) :
    -Complex.I*(ddq*u+2*dq*du+star q*ddu+11/r*(dq*u+star q*du)-η/r^2*(star q*u))-
      r/2*(dq*u+star q*du)+(-a-Complex.I*b)*(star q*u)+Complex.I*
        (star (((m+1 : ℕ) : ℂ)*q^m*star q^m)*(star q*u)+
          star ((m : ℂ)*q^(m+1)*star q^(m-1))*(q*v))=
    star q*(-Complex.I*(ddu+(11/r+2*dq/star q)*du-η/r^2*u)-r/2*du+
      Complex.I*(m : ℂ)*((‖q‖^(2*m) : ℝ) : ℂ)*(u+v)) := by
  rw [spectralPowerGauge_conjugate]
  have h := spectralRadialProductGauge r a b ((‖q‖^(2*m) : ℝ) : ℂ)
    η (-1) (star q) dq ddq u du ddu hq (by
      simpa only [neg_mul,one_mul,mul_neg,neg_neg,sub_eq_add_neg] using hstat)
  simp only [neg_mul,one_mul] at h
  push_cast at h ⊢
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialEigenpairGauge
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical radial eigenvalue equation conjugates to the circular gauge system. -/

namespace DefocusingNLS

theorem spectralRadialEigenpairGauge (a b : ℝ) (m : ℕ) (η lam : ℂ)
    (Q U V : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (he : IsHarmonicRadialEigenpair a b m Q η lam
      (fun r => Q r*U r) (fun r => star (Q r)*V r))
    (r : ℝ) (hr : 0 < r) (hQn : Q r ≠ 0)
    (hstat : Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*Q r=0) :
    (lam*U r=Complex.I*(deriv (deriv U) r+
      (11/(r : ℂ)+2*deriv Q r/Q r)*deriv U r-η/(r : ℂ)^2*U r)-
      (r : ℂ)/2*deriv U r-
      Complex.I*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*(U r+V r)) ∧
    (lam*V r= -Complex.I*(deriv (deriv V) r+
      (11/(r : ℂ)+2*star (deriv Q r)/star (Q r))*deriv V r-η/(r : ℂ)^2*V r)-
      (r : ℂ)/2*deriv V r+
      Complex.I*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*(V r+U r)) := by
  let Qb := fun t => star (Q t)
  have hQb : ContDiff ℝ 2 Qb := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hQ
  have hprod : deriv (fun t => Q t*U t) r=deriv Q r*U r+Q r*deriv U r :=
    ((hQ.differentiable (by norm_num) r).hasDerivAt.mul
      (hU.differentiable (by norm_num) r).hasDerivAt).deriv
  have hprodb : deriv (fun t => Qb t*V t) r=deriv Qb r*V r+Qb r*deriv V r :=
    ((hQb.differentiable (by norm_num) r).hasDerivAt.mul
      (hV.differentiable (by norm_num) r).hasDerivAt).deriv
  have hstatb : -Complex.I*(deriv (deriv Qb) r+11/(r : ℂ)*deriv Qb r)-
      (r : ℂ)/2*deriv Qb r+(-(a : ℂ)-Complex.I*(b : ℂ))*star (Q r)+
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*star (Q r)=0 := by
    dsimp only [Qb]
    rw [deriv.star',deriv.star']
    have h := congrArg star hstat
    simp only [Complex.star_def,map_add,map_sub,map_mul,map_div₀,map_neg,
      Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_zero] at h ⊢
    linear_combination h
  obtain ⟨hp,hm⟩ := he r hr
  rw [spectralRadialProduct_deriv_two Q U hQ hU r,hprod] at hp
  change lam*(Qb r*V r)=_ at hm
  rw [spectralRadialProduct_deriv_two Qb V hQb hV r,hprodb] at hm
  have hpalg := spectralRadialLinearizedProduct m (r : ℂ) a b η
    (Q r) (deriv Q r) (deriv (deriv Q) r) (U r) (deriv U r)
    (deriv (deriv U) r) (V r) hQn hstat
  have hmalg := spectralRadialLinearizedConjugate m (r : ℂ) a b η
    (Q r) (deriv Qb r) (deriv (deriv Qb) r) (V r) (deriv V r)
    (deriv (deriv V) r) (U r) (star_ne_zero.mpr hQn) hstatb
  push_cast at hp hm hpalg hmalg ⊢
  constructor
  · apply (mul_left_cancel₀ hQn)
    linear_combination hp+hpalg
  · have hd : deriv Qb r=star (deriv Q r) := deriv.star
    rw [hd] at hm hmalg
    apply (mul_left_cancel₀ (star_ne_zero.mpr hQn))
    change lam*(star (Q r)*V r)=_ at hm
    linear_combination hm+hmalg

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialRealGauge
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real-coordinate complexification of the actual two-channel radial equation. -/

namespace DefocusingNLS

theorem spectralRadialRealGauge (a b : ℝ) (m : ℕ) (η lam : ℂ)
    (Q f g : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q η lam
      (fun r => Q r*(f r+Complex.I*g r)) (fun r => star (Q r)*(f r-Complex.I*g r)))
    (r : ℝ) (hr : 0 < r) (hQn : Q r ≠ 0)
    (hstat : Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+(-(a : ℂ)+Complex.I*(b : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*m) : ℝ) : ℂ)*Q r=0) :
    (lam*f r=-(deriv (deriv g) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv g r-
      η/(r : ℂ)^2*g r)-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv f r) ∧
    (lam*g r=deriv (deriv f) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv f r-
      η/(r : ℂ)^2*f r-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv g r-
      2*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*f r) := by
  let U := fun t => f t+Complex.I*g t
  let V := fun t => f t-Complex.I*g t
  have hU : ContDiff ℝ 2 U := hf.add (contDiff_const.mul hg)
  have hV : ContDiff ℝ 2 V := hf.sub (contDiff_const.mul hg)
  have hdu : deriv U=fun t => deriv f t+Complex.I*deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.add
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul Complex.I)).deriv
  have hdv : deriv V=fun t => deriv f t-Complex.I*deriv g t := by
    funext t
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.sub
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul Complex.I)).deriv
  have hf2 := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hg2 := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hddu : deriv (deriv U) r=deriv (deriv f) r+Complex.I*deriv (deriv g) r := by
    rw [hdu]
    exact ((hf2 r).hasDerivAt.add ((hg2 r).hasDerivAt.const_mul Complex.I)).deriv
  have hddv : deriv (deriv V) r=deriv (deriv f) r-Complex.I*deriv (deriv g) r := by
    rw [hdv]
    exact ((hf2 r).hasDerivAt.sub ((hg2 r).hasDerivAt.const_mul Complex.I)).deriv
  obtain ⟨hp,hm⟩ := spectralRadialEigenpairGauge a b m η lam Q U V hQ hU hV he r hr hQn hstat
  apply spectralCircularGaugeSplit (r : ℂ) η lam (m : ℂ)
    ((‖Q r‖^(2*m) : ℝ) : ℂ) (deriv Q r/Q r) (star (deriv Q r)/star (Q r))
    (f r) (deriv f r) (deriv (deriv f) r) (g r) (deriv g r) (deriv (deriv g) r)
  · rw [hddu,hdu] at hp
    dsimp only [U,V] at hp
    convert hp using 1
    all_goals try with_reducible_and_instances rfl
    ring
  · rw [hddv,hdv] at hm
    dsimp only [U,V] at hm
    convert hm using 1
    all_goals try with_reducible_and_instances rfl
    ring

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

theorem radialMatchedGauge_equation (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η lam : ℂ) (F G f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpair : ∀ r, (radialMatchedEvenProfile n z r*(f r+Complex.I*g r),
      star (radialMatchedEvenProfile n z r)*(f r-Complex.I*g r))=(F r,G r))
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) η lam F G) :
    IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g := by
  let Q := radialMatchedEvenProfile n z
  have hF : (fun r => Q r*(f r+Complex.I*g r))=F := funext (fun r => congrArg Prod.fst (hpair r))
  have hG : (fun r => star (Q r)*(f r-Complex.I*g r))=G := funext (fun r => congrArg Prod.snd (hpair r))
  have hE : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      Q η lam (fun r => Q r*(f r+Complex.I*g r))
      (fun r => star (Q r)*(f r-Complex.I*g r)) := by
    rw [hF,hG]
    intro r hr
    simpa only [Q,radialMatchedEvenProfile_nonneg n z r hr.le] using he r hr
  intro r hr
  exact spectralRadialRealGauge _ _ _ η lam Q f g
    ((radialMatchedEvenProfile_contDiff n z hX hz).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hf hg hE r hr
    (radialMatchedEvenProfile_ne_zero n z hX r)
    (radialMatchedEvenProfile_stationary n z hX hz r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLogGaugeCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex logarithmic coefficients equal the real mass and transport coefficients. -/

namespace DefocusingNLS

theorem spectralLogGauge_mass (q dq : ℂ) :
    dq/q+star dq/star q=((2*(star q*dq).re/Complex.normSq q : ℝ) : ℂ) := by
  have hs : star (dq/q)=star dq/star q := by simp only [star_div₀]
  rw [show 2*(star q*dq).re/Complex.normSq q=2*((star q*dq).re/Complex.normSq q) by ring,
    ← hs,← complex_logDerivative_re]
  generalize dq/q=v
  apply Complex.ext <;> simp
  ring

theorem spectralLogGauge_transport (q dq : ℂ) (r : ℝ) :
    (r : ℂ)/2-Complex.I*(dq/q-star dq/star q)=
      ((r/2+2*(star q*dq).im/Complex.normSq q : ℝ) : ℂ) := by
  have hs : star (dq/q)=star dq/star q := by simp only [star_div₀]
  rw [show 2*(star q*dq).im/Complex.normSq q=2*((star q*dq).im/Complex.normSq q) by ring,
    ← hs,← complex_logDerivative_im]
  generalize dq/q=v
  apply Complex.ext <;> simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficients of the actual gauge equation are precisely those of the weak pencil. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGauge_coefficients (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let Q := radialMatchedEvenProfile n z
    let μ := radialMatchedMassFunction n z
    let A := radialMatchedTransportFunction n z
    HasDerivAt μ (2*(star (Q r)*deriv Q r).re) r ∧
    HasDerivAt A ((6-2*radialShootingA n)*μ r-11/r*A r) r ∧
    (deriv Q r/Q r+star (deriv Q r)/star (Q r)=
      ((2*(star (Q r)*deriv Q r).re : ℝ) : ℂ)/(μ r : ℂ)) ∧
    ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r))=
      (A r : ℂ)/(μ r : ℂ)) := by
  dsimp only
  have he := radialMatchedEvenProfile_eventuallyEq n z r hr
  have hμ : HasDerivAt (radialMatchedMassFunction n z)
      (2*(star (radialMatchedProfile n z r)*deriv (radialMatchedProfile n z) r).re) r := by
    have h := radialComplexNormSq_hasDerivAt (radialMatchedProfile n z) r
      (radialMatchedProfile_differentiable n z hX hz r)
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun t => Complex.sq_norm (radialMatchedProfile n z t))
  have hAeq (t : ℝ) (ht : 0 < t) : radialMatchedTransportFunction n z t=
      radialWeightedFlux (radialMatchedProfile n z) t :=
    (radialMatchedWeightedFlux_average_nonneg n z hX hz t ht.le).symm
  have hA := (radialMatchedWeightedFlux_hasDerivAt n z hX hz r hr).congr_of_eventuallyEq
    (show radialMatchedTransportFunction n z =ᶠ[𝓝 r] radialWeightedFlux (radialMatchedProfile n z) from by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hAeq t ht)
  have hm : radialMatchedMassFunction n z r=Complex.normSq (radialMatchedEvenProfile n z r) := by
    rw [he.eq_of_nhds]
    exact Complex.sq_norm _
  have hmn : radialMatchedMassFunction n z r ≠ 0 := by
    rw [hm]
    exact (Complex.normSq_pos.mpr (radialMatchedEvenProfile_ne_zero n z hX r)).ne'
  have hAvalue : radialMatchedTransportFunction n z r=
      r/2*Complex.normSq (radialMatchedEvenProfile n z r)+
        2*(star (radialMatchedEvenProfile n z r)*deriv (radialMatchedEvenProfile n z) r).im := by
    rw [hAeq r hr]
    simp only [radialWeightedFlux,he.eq_of_nhds,he.deriv_eq]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [he.eq_of_nhds,he.deriv_eq] using hμ
  · simpa only [← hAeq r hr,radialMatchedMassFunction,Complex.sq_norm] using hA
  · rw [spectralLogGauge_mass,← hm]
    push_cast
    rfl
  · rw [spectralLogGauge_transport,hAvalue,← hm]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hmn]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Divergence identities for the finite-pressure radial eigenvalue system. -/

namespace DefocusingNLS

/-- Differentiating the two actual fluxes gives precisely the weak-system sources. -/
theorem spectralGaugeClassicalFlux (μ A : ℝ → ℝ) (f g : ℝ → ℂ)
    (r dμ c : ℝ) (η lam pressure : ℂ) (hr : r ≠ 0) (hμn : μ r ≠ 0)
    (hμ : HasDerivAt μ dμ r)
    (hA : HasDerivAt A (c*μ r-11/r*A r) r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hdf : DifferentiableAt ℝ (deriv f) r) (hdg : DifferentiableAt ℝ (deriv g) r)
    (heF : lam*f r=-(deriv (deriv g) r+
      (11/(r : ℂ)+(dμ : ℂ)/(μ r : ℂ))*deriv g r-η/(r : ℂ)^2*g r)-
        (A r : ℂ)/(μ r : ℂ)*deriv f r)
    (heG : lam*g r=deriv (deriv f) r+
      (11/(r : ℂ)+(dμ : ℂ)/(μ r : ℂ))*deriv f r-η/(r : ℂ)^2*f r-
        (A r : ℂ)/(μ r : ℂ)*deriv g r-pressure*f r) :
    HasDerivAt (spectralGaugeFirstFlux μ A f g)
      (η*(r : ℂ)^9*(μ r : ℂ)*f r+
        (r : ℂ)^11*(μ r : ℂ)*(pressure*f r+(lam-(c : ℂ))*g r)) r ∧
    HasDerivAt (spectralGaugeSecondFlux μ A f g)
      (η*(r : ℂ)^9*(μ r : ℂ)*g r+
        (r : ℂ)^11*(μ r : ℂ)*((c : ℂ)-lam)*f r) r := by
  have hpow := ((hasDerivAt_id r).ofReal_comp).pow 11
  have hfirst := hpow.mul ((hμ.ofReal_comp.mul hdf.hasDerivAt).sub
    (hA.ofReal_comp.mul hg.hasDerivAt))
  have hsecond := hpow.mul ((hμ.ofReal_comp.mul hdg.hasDerivAt).add
    (hA.ofReal_comp.mul hf.hasDerivAt))
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hμC : (μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμn
  constructor
  · apply hfirst.congr_deriv
    dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    push_cast
    linear_combination (norm := (field_simp [hrC,hμC] <;> ring_nf))
      -(r : ℂ)^11*(μ r : ℂ)*heG
  · apply hsecond.congr_deriv
    dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    push_cast
    linear_combination (norm := (field_simp [hrC,hμC] <;> ring_nf))
      (r : ℂ)^11*(μ r : ℂ)*heF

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

theorem radialMatchedGauge_flux (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g)
      (radialMatchedGaugeFirstSource n z η lam f g r) r ∧
    HasDerivAt (spectralGaugeSecondFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g)
      (radialMatchedGaugeSecondSource n z η lam f g r) r := by
  obtain ⟨hμ,hA,hlog,hvel⟩ := radialMatchedGauge_coefficients n z hX hz r hr
  obtain ⟨hF,hG⟩ := he r hr
  simp only [add_assoc,hlog,hvel] at hF hG
  have hμn : radialMatchedMassFunction n z r ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le))
  have h := spectralGaugeClassicalFlux (radialMatchedMassFunction n z)
    (radialMatchedTransportFunction n z) f g r
    (2*(star (radialMatchedEvenProfile n z r)*deriv (radialMatchedEvenProfile n z) r).re)
    (6-2*radialShootingA n) η lam
    (2*((n+radialInnerShootingThreshold : ℕ) : ℂ)*
      ((‖radialMatchedEvenProfile n z r‖^(2*(n+radialInnerShootingThreshold)) : ℝ) : ℂ))
    hr.ne' hμn hμ hA
    (hf.differentiable (by norm_num) r) (hg.differentiable (by norm_num) r)
    ((hf.deriv' (n := 1)).differentiable (by norm_num) r)
    ((hg.deriv' (n := 1)).differentiable (by norm_num) r) hF hG
  simpa only [radialMatchedGaugeFirstSource,radialMatchedGaugeSecondSource,
    radialMatchedEvenProfile_nonneg n z r hr.le] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialModeTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One nonzero scalar trace separates a radial mode line -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialModeTrace_exists {a b : ℝ} {m N : ℕ} {Q : ℝ → ℂ} {η lam : ℂ}
    (u : RadialSpectralMode a b m N Q η lam) :
    ∃ first : Bool, ∃ r : ℝ, 0 < r ∧ radialModeTrace u first r ≠ 0 := by
  obtain ⟨r, hr, h | h⟩ := u.nonzero
  · exact ⟨true, r, hr, h⟩
  · exact ⟨false, r, hr, h⟩

theorem RadialModeLine.trace_ne_zero {n ell N : ℕ} {z : ProfileMatchingBall} {lam : ℂ}
    (h : RadialModeLine n z ell N lam)
    (u v : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n + radialInnerShootingThreshold) N (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam)
    (first : Bool) (r : ℝ) (hr : 0 < r) (hu : radialModeTrace u first r ≠ 0) :
    radialModeTrace v first r ≠ 0 := by
  obtain ⟨c, hc⟩ := h u v
  have hv : radialModeTrace v first r = c * radialModeTrace u first r := by
    cases first
    · exact (hc r hr).2
    · exact (hc r hr).1
  intro hz
  have hcz : c = 0 := (mul_eq_zero.mp (hv.symm.trans hz)).resolve_right hu
  obtain ⟨t, ht, hf | hg⟩ := v.nonzero
  · exact hf (by rw [(hc t ht).1, hcz, zero_mul])
  · exact hg (by rw [(hc t ht).2, hcz, zero_mul])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTrace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Vanishing of a specified harmonic channel from radial exclusion -/

open Set MeasureTheory
open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_contour_harmonic_zero_of_exclusion (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (w : P.range) (he : G w = lam • w)
    (ell : ℕ) (Y : E → ℂ)
    (hYs : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x)
    (hYr : ∀ (x : E) (t : ℝ), 0 < t → Y (t • x) = Y x)
    (hYe : ∀ x : E, x ≠ 0 → Δ Y x = -(((ell : ℂ) * (ell + 10)) / (‖x‖ ^ 2 : ℝ)) * Y x)
    (hreject : ∀ u : RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam,
      u.first = harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
        ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x) →
      u.second = harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
        ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x) → False) :
    ∀ r : ℝ, 0 < r →
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
        ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x) r = 0 ∧
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
        ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x) r = 0 := by
  intro r hr
  by_contra hzero
  have hne : harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
      ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x) r ≠ 0 ∨
      harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM (radialShootingA n) N
      ha ha1 hk (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x) r ≠ 0 := by
    tauto
  obtain ⟨u, hu, hv⟩ := homogeneous_matched_contour_specified_radialMode n z hX hz N ha ha1 hk q hq
    P hcomm hfin G hG lam w he ell Y hYs hYr hYe ⟨r, hr, hne⟩
  exact hreject u hu hv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicSeparation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A scalar trace of the allowed angular degree separates a contour eigenspace -/

open Set MeasureTheory
open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_contour_harmonic_trace_separates (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (w : P.range) (he : G w = lam • w)
    (ell₀ : ℕ)
    (hclass : ∀ (ell : ℕ), Nonempty (RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam) → ell = ell₀)
    (hline : RadialModeLine n z ell₀ 9 lam)
    (u₀ : RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell₀ : ℂ) * (ell₀ + 10)) lam)
    (first : Bool) (r₀ : ℝ) (hr₀ : 0 < r₀) (hu₀ : radialModeTrace u₀ first r₀ ≠ 0)
    (htrace : ∀ (p : PhysicalRealPolynomial), p.IsHomogeneous ell₀ →
      physicalPolynomialLaplacian p = 0 →
      homogeneousPairHarmonicMoment (radialShootingA n) N ha ha1 hk
        (physicalHarmonicExtension p ell₀)
        (continuous_harmonicSphere _ (physicalHarmonicExtension_contDiffAt p ell₀)) first r₀ w = 0) :
    w = 0 := by
  let F : E → ℂ := fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).1 x
  let H : E → ℂ := fun x => homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N).2 x
  have hall (p : PhysicalRealPolynomial) (ell : ℕ) (hp : p.IsHomogeneous ell)
      (hDp : physicalPolynomialLaplacian p = 0) :
      ∀ r : ℝ, 0 < r →
        harmonicAngularCoefficient (physicalHarmonicExtension p ell) F r = 0 ∧
        harmonicAngularCoefficient (physicalHarmonicExtension p ell) H r = 0 := by
    apply homogeneous_contour_harmonic_zero_of_exclusion n z hX hz N ha ha1 hk q hq
      P hcomm hfin G hG lam w he ell (physicalHarmonicExtension p ell)
      (physicalHarmonicExtension_contDiffAt p ell)
      (physicalHarmonicExtension_ray p ell hp)
      (physicalHarmonicExtension_laplacian p ell hp hDp)
    intro u hu hv
    have hel := hclass ell ⟨u⟩
    subst ell
    have ht := htrace p hp hDp
    have hne := hline.trace_ne_zero u₀ u first r₀ hr₀ hu₀
    apply hne
    cases first
    · change u.second r₀ = 0
      rw [hv]
      exact ht
    · change u.first r₀ = 0
      rw [hu]
      exact ht
  have hF : F = 0 := physical_zero_of_harmonic_coefficients F
    (homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk _).continuous
    (fun p ell hp hd r hr => (hall p ell hp hd r hr).1)
  have hH : H = 0 := physical_zero_of_harmonic_coefficients H
    (homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk _).continuous
    (fun p ell hp hd r hr => (hall p ell hp hd r hr).2)
  by_contra hw
  have hne := homogeneous_physical_pair_nonzero (radialShootingA n) N ha ha1 hk
    (w : HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N)
    (fun h => hw (Subtype.ext h))
  obtain ⟨x, hx | hx⟩ := hne
  · exact hx (congrFun hF x)
  · exact hx (congrFun hH x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalLowDegreeMoments
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Constant and coordinate moments determine degrees zero and one -/

open MvPolynomial

namespace DefocusingNLS

theorem physicalPolynomial_zero_degree_map (L : PhysicalRealPolynomial →ₗ[ℝ] ℂ)
    (hL : L 1 = 0) (p : PhysicalRealPolynomial) (hp : p.IsHomogeneous 0) : L p = 0 := by
  have he : p = C (p.coeff 0) := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 12)).mpr hp)
  rw [he, C_eq_smul_one, map_smul, hL, smul_zero]

theorem physicalPolynomial_one_degree_map (L : PhysicalRealPolynomial →ₗ[ℝ] ℂ)
    (hL : ∀ j : Fin 12, L (X j) = 0) (p : PhysicalRealPolynomial)
    (hp : p.IsHomogeneous 1) : L p = 0 := by
  have hs : homogeneousSubmodule (Fin 12) ℝ 1 ≤ L.ker := by
    rw [homogeneousSubmodule_one_eq_span_X]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hL j
  exact hs hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialMoment
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial linearity of a fixed-radius homogeneous observation -/

open MeasureTheory

namespace DefocusingNLS

theorem homogeneousPairHarmonicMoment_eq_sphere (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (p : PhysicalRealPolynomial) (ell : ℕ) (first : Bool) (r : ℝ)
    (u : HomogeneousY a k × HomogeneousY a k) :
    homogeneousPairHarmonicMoment a k ha ha1 hk (physicalHarmonicExtension p ell)
      (continuous_harmonicSphere _ (physicalHarmonicExtension_contDiffAt p ell)) first r u =
      physicalSphereMoment (homogeneousPairSphereFunction a k ha ha1 hk first r u)
        (physicalSpherePolynomial p) := by
  cases first <;>
    change (∫ z : PhysicalUnitSphere, physicalHarmonicExtension p ell z.1 * _ ∂physicalSphereMeasure) = _ <;>
    simp only [physicalHarmonicExtension_sphere] <;> rfl

theorem homogeneousPairPolynomialMoment_complete (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ell : ℕ)
    {J : Type*} (p : J → PhysicalRealPolynomial)
    (hspan : ∀ L : PhysicalRealPolynomial →ₗ[ℝ] ℂ, (∀ j, L (p j) = 0) →
      ∀ q : PhysicalRealPolynomial, q.IsHomogeneous ell → L q = 0)
    (first : Bool) (r : ℝ) (u : HomogeneousY a k × HomogeneousY a k)
    (hu : ∀ j, homogeneousPairHarmonicMoment a k ha ha1 hk (physicalHarmonicExtension (p j) ell)
      (continuous_harmonicSphere _ (physicalHarmonicExtension_contDiffAt (p j) ell)) first r u = 0) :
    ∀ q : PhysicalRealPolynomial, q.IsHomogeneous ell →
      homogeneousPairHarmonicMoment a k ha ha1 hk (physicalHarmonicExtension q ell)
        (continuous_harmonicSphere _ (physicalHarmonicExtension_contDiffAt q ell)) first r u = 0 := by
  let L := (physicalSphereMoment (homogeneousPairSphereFunction a k ha ha1 hk first r u)).comp
    physicalSpherePolynomial.toLinearMap
  have hp (j : J) : L (p j) = 0 := by
    have hj := hu j
    rw [homogeneousPairHarmonicMoment_eq_sphere] at hj
    exact hj
  intro q hq
  rw [homogeneousPairHarmonicMoment_eq_sphere]
  exact hspan L hp q hq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAngularDimension
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The angular dimension bound from a single radial mode line -/

open Set MeasureTheory
open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_contour_eigenspace_dimension (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G))
    (lam : ℂ) (ell₀ : ℕ)
    (hclass : ∀ (ell : ℕ), Nonempty (RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam) → ell = ell₀)
    (hline : RadialModeLine n z ell₀ 9 lam)
    {J : Type*} [Fintype J] (p : J → PhysicalRealPolynomial)
    (hspan : ∀ L : PhysicalRealPolynomial →ₗ[ℝ] ℂ, (∀ j, L (p j) = 0) →
      ∀ q : PhysicalRealPolynomial, q.IsHomogeneous ell₀ → L q = 0) :
    Module.finrank ℂ (Module.End.eigenspace G.toLinearMap lam) ≤ Fintype.card J := by
  classical
  let S := Module.End.eigenspace G.toLinearMap lam
  by_cases hs : S = ⊥
  · change Module.finrank ℂ S ≤ _
    rw [hs]
    simp
  obtain ⟨w, hws, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  have he : G w = lam • w := Module.End.mem_eigenspace_iff.mp hws
  obtain ⟨ell, ⟨u₀⟩⟩ := homogeneous_matched_contour_radialMode_fixed n z hX hz N ha ha1 hk
    q hq P hcomm hfin G hG lam w hw he
  have hel := hclass ell ⟨u₀⟩
  subst ell
  obtain ⟨first, r₀, hr₀, hu₀⟩ := radialModeTrace_exists u₀
  let L : S →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j =>
    (homogeneousPairHarmonicMoment (radialShootingA n) N ha ha1 hk
      (physicalHarmonicExtension (p j) ell₀)
      (continuous_harmonicSphere _ (physicalHarmonicExtension_contDiffAt (p j) ell₀)) first r₀).comp
      (P.range.subtype.comp S.subtype)
  have hker : ∀ v : S, L v = 0 → v = 0 := by
    intro v hv
    apply Subtype.ext
    apply homogeneous_contour_harmonic_trace_separates n z hX hz N ha ha1 hk q hq P hcomm
      hfin G hG lam v.val (Module.End.mem_eigenspace_iff.mp v.property)
      ell₀ hclass hline u₀ first r₀ hr₀ hu₀
    intro q hq _
    exact homogeneousPairPolynomialMoment_complete (radialShootingA n) N ha ha1 hk ell₀
      p hspan first r₀ v.val (fun j => congrFun hv j) q hq
  have hinj : Function.Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, huv, sub_self]
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] using L.finrank_le_finrank_of_injective hinj

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialHardyWeight
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Hardy weight in dimension twelve, with its exact flux derivative. -/

open scoped ContDiff
namespace DefocusingNLS

theorem radialHardyWeight_pos (a r : ℝ) : 0 < radialHardyWeight a r :=
  Real.rpow_pos_of_pos (by positivity) _

theorem radialHardyWeight_hasDerivAt (a r : ℝ) :
    HasDerivAt (radialHardyWeight a)
      (-4*a*r/(1+r^2)*radialHardyWeight a r) r := by
  have hb : 0 < 1+r^2 := by positivity
  have h := (((hasDerivAt_id r).pow 2).const_add 1).rpow_const
    (p := -2*a) (Or.inl hb.ne')
  apply h.congr_deriv
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,
    Real.rpow_sub_one hb.ne']
  unfold radialHardyWeight
  ring

theorem radialHardyWeight_continuous (a : ℝ) : Continuous (radialHardyWeight a) :=
  continuous_iff_continuousAt.mpr (fun r => (radialHardyWeight_hasDerivAt a r).continuousAt)

theorem radialHardyFlux_hasDerivAt (a r : ℝ) :
    HasDerivAt (radialHardyFlux a)
      (r^9*radialHardyWeight a r*(10-4*a*r^2/(1+r^2))) r := by
  have h := ((hasDerivAt_id r).pow 10).mul (radialHardyWeight_hasDerivAt a r)
  apply h.congr_deriv
  norm_num only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,one_mul,mul_one]
  ring

theorem radialHardyFlux_deriv_lower (a r : ℝ) (_ha : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hr : 0 ≤ r) :
    8*r^9*radialHardyWeight a r ≤ deriv (radialHardyFlux a) r := by
  rw [(radialHardyFlux_hasDerivAt a r).deriv]
  have hb : 0 < 1+r^2 := by positivity
  have hq : 4*a*r^2/(1+r^2) ≤ 2 := by
    apply (div_le_iff₀ hb).mpr
    nlinarith [sq_nonneg r,mul_nonneg (show 0 ≤ 2-4*a by linarith) (sq_nonneg r)]
  have hm := mul_le_mul_of_nonneg_left (show 8 ≤ 10-4*a*r^2/(1+r^2) by linarith)
    (mul_nonneg (pow_nonneg hr 9) (radialHardyWeight_pos a r).le)
  nlinarith

theorem radialHardyFlux_zero (a : ℝ) : radialHardyFlux a 0=0 := by
  simp [radialHardyFlux]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialHardyInequality
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A Hardy inequality with the exact radial weight, uniform for small powers. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem radialHardyFlux_deriv_continuous (a : ℝ) :
    Continuous (deriv (radialHardyFlux a)) := by
  have he : deriv (radialHardyFlux a)=fun r =>
      r^9*radialHardyWeight a r*(10-4*a*r^2/(1+r^2)) := by
    funext r
    exact (radialHardyFlux_hasDerivAt a r).deriv
  rw [he]
  have hρ := radialHardyWeight_continuous a
  have hc : Continuous (fun r : ℝ => 4*a*r^2/(1+r^2)) :=
    ((continuous_const.mul continuous_const).mul (continuous_id.pow 2)).div
      (continuous_const.add (continuous_id.pow 2)) (fun r => by positivity)
  exact ((continuous_id.pow 9).mul hρ).mul (continuous_const.sub hc)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMassDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonsingular derivative of the radial mass density and its logarithmic form. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialMassDensity_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) :
    HasDerivAt (radialMassDensity n z) (radialMassSlope n z r) r := by
  have h := ((hasDerivAt_id r).pow 11).mul
    (radialComplexNormSq_hasDerivAt (radialMatchedProfile n z) r
      (radialMatchedProfile_differentiable n z hX hz r))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [radialMassDensity,Pi.mul_apply,Pi.pow_apply,id_eq,Complex.sq_norm]
  · simp only [radialMassSlope,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one,
      Complex.sq_norm]
    ring

theorem radialMassSlope_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (radialMassSlope n z) (Icc 0 R) := by
  have hQ := (radialMatchedProfile_differentiable n z hX hz).continuous
  have hD := radialMatchedProfile_derivative_continuousOn n z hX hz R
  have hJ := Complex.continuous_re.comp_continuousOn (hQ.continuousOn.star.mul hD)
  exact (((continuous_const.mul (continuous_id.pow 10)).mul (hQ.norm.pow 2)).continuousOn).add
    ((continuous_const.mul (continuous_id.pow 11)).continuousOn.mul hJ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTransportIntegration
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted integration by parts for the actual radial transport field. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMassDensity_continuous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) : Continuous (radialMassDensity n z) := by
  have hQ := (radialMatchedProfile_differentiable n z hX hz).continuous
  exact (continuous_id.pow 11).mul (hQ.norm.pow 2)

theorem radialMassFlux_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (radialMassFlux n z) (Icc 0 R) := by
  let Q := radialMatchedProfile n z
  have hQ : ContinuousOn Q (Icc 0 R) :=
    (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
  have hD := radialMatchedProfile_derivative_continuousOn n z hX hz R
  have hN := Complex.continuous_normSq.comp_continuousOn hQ
  have hJ := Complex.continuous_im.comp_continuousOn (hQ.star.mul hD)
  have hF : ContinuousOn (radialWeightedFlux Q) (Icc 0 R) :=
    ((continuous_id.div_const 2).continuousOn.mul hN).add (hJ.const_mul 2)
  have hc := (continuous_id.pow 11).continuousOn.mul hF
  apply hc.congr
  intro r hr
  exact radialMassFlux_eq n z hX hz r hr.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformTailDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A single large-radius deformation bound for every sufficiently large matched power. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_uniform_tail_deformation :
    ∃ R N : ℕ, ∀ n, N ≤ n → ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ r : ℝ, (R : ℝ) ≤ r →
        HasPositiveMatchedDeformation n z r := by
  classical
  by_contra h
  have hf (R N : ℕ) : ∃ n, N ≤ n ∧ ∃ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) ∧
      radialMatchingMap n z=0 ∧ ∃ r : ℝ, (R : ℝ) ≤ r ∧
        ¬ HasPositiveMatchedDeformation n z r := by
    by_contra hh
    apply h
    refine ⟨R,N,?_⟩
    intro n hn z hX hz r hr
    by_contra hb
    exact hh ⟨n,hn,z,hX,hz,r,hr,hb⟩
  choose f hf z hX hm r hr hbad using hf
  let a : ℕ → ℕ := Nat.rec 0 (fun i b => f i b+1)
  let s : ℕ → ℕ := fun i => f i (a i)
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    have hh := hf (i+1) (a (i+1))
    change f i (a i) < f (i+1) (a (i+1))
    have ha : a (i+1)=f i (a i)+1 := rfl
    exact (show f i (a i) < a (i+1) by rw [ha]; omega).trans_le hh)
  obtain ⟨z₀,σ,hσ,hz⟩ := CompactSpace.tendsto_subseq (fun i => z i (a i))
  have hrinf : Tendsto (fun i => r i (a i)) atTop atTop := by
    apply tendsto_atTop_mono (fun i => hr i (a i))
    exact tendsto_natCast_atTop_atTop
  have hd := radialMatched_moving_deformation (s ∘ σ) (hs.comp hσ)
    (fun i => z (σ i) (a (σ i))) z₀ hz (fun i => r (σ i) (a (σ i)))
    (hrinf.comp hσ.tendsto_atTop) (fun i => hX (σ i) (a (σ i)))
    (fun i => hm (σ i) (a (σ i)))
  have h1 := hd.1.eventually (lt_mem_nhds (show (1/4 : ℝ)<1/2 by norm_num))
  have h2 := hd.2.eventually (lt_mem_nhds (show (1/4 : ℝ)<1/2 by norm_num))
  obtain ⟨i,hi1,hi2⟩ := (h1.and h2).exists
  apply hbad (σ i) (a (σ i))
  exact ⟨hi1.le,hi2.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Direct positive deformation in the inner ball from the proved slope estimate. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialVelocity_hasDerivAt_zero (c : ℝ) (A : ℝ → ℝ)
    (hA : Continuous A) (hn : A 0 ≠ 0) :
    HasDerivAt (radialVelocity c A) (c/12) 0 := by
  have hq : ContinuousAt (radialVelocityRatio c A) 0 :=
    (continuous_const.mul (continuous_radialAverage (fun r => (A r)^2) (hA.pow 2))).continuousAt.div
      (hA.pow 2).continuousAt (pow_ne_zero 2 hn)
  have hq0 : radialVelocityRatio c A 0=c/12 := by
    unfold radialVelocityRatio
    rw [radialAverage_zero]
    field_simp [hn]
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [← hq0]
  apply (hq.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := hr
  simp only [slope,radialVelocity,smul_eq_mul,vsub_eq_sub,zero_mul,sub_zero]
  field_simp [hr0]

theorem radialMatched_inner_deformation (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    (3/10 : ℝ) ≤ deriv (radialMatchedVelocity n z) r ∧
      (3/10 : ℝ) ≤ radialVelocityRatio (6-2*radialShootingA n)
        (fun t => ‖radialMatchedProfile n z t‖) r := by
  let A := fun t => ‖radialMatchedProfile n z t‖
  let c := 6-2*radialShootingA n
  let w := radialVelocity c A
  have hc : c ∈ Icc (599/100 : ℝ) 6 := by
    rw [show c=(radialShootingInnerData n (profileMatchingParameter z)).c from
      (radialShootingInner_c_eq n (profileMatchingParameter z)).symm]
    exact (radialShootingInnerData n (profileMatchingParameter z)).hc
  have hA : Continuous A := (radialMatchedProfile_differentiable n z hX hz).continuous.norm
  have hAI (t : ℝ) (ht : t ∈ Icc 0 innerBoundaryRadius) :
      A t ∈ Icc (999/1000 : ℝ) 1 := (radialMatchedAmplitude_inner_bounds n z t ht).1
  have hq := radialVelocityRatio_bounds c innerBoundaryRadius hc A hA hAI r hr
  refine ⟨?_,by linarith [hq.1]⟩
  change (3/10 : ℝ) ≤ deriv w r
  by_cases hr0 : r=0
  · subst r
    have hn : A 0 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hAI 0 hr).1)
    rw [(radialVelocity_hasDerivAt_zero c A hA hn).deriv]
    linarith [hc.1]
  · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hw0 : 0 ≤ w r := mul_nonneg hr.1 (le_trans (by norm_num) hq.1)
    have hw2 := (radialMatchedInnerPotential_bounds n z hX hz r hr).2
    have hwle : w r ≤ 2 := by change (w r)^2 ≤ 3 at hw2; nlinarith
    have hAr := hAI r hr
    have hAp : 0 < A r := lt_of_lt_of_le (by norm_num) hAr.1
    have hd := radialMatchedInnerSlope_bound n z hX hz r hr
    have hm : (100 : ℝ) ≤ ((n+radialInnerShootingThreshold : ℕ) : ℝ) := by
      exact_mod_cast radialShootingIndex_large n z
    have hdsmall : deriv A r ≤ (1/100 : ℝ) := by
      have hm2 : (10000 : ℝ) ≤ ((n+radialInnerShootingThreshold : ℕ) : ℝ)^2 := by nlinarith
      have hh : 100/((n+radialInnerShootingThreshold : ℕ) : ℝ)^2 ≤ (1/100 : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      exact hd.trans hh
    have hterm : 2*w r*deriv A r/A r ≤ (1/20 : ℝ) := by
      apply (div_le_iff₀ hAp).mpr
      have hh := mul_le_mul_of_nonneg_left hdsmall
        (show 0 ≤ (2 : ℝ)*w r from mul_nonneg (by norm_num) hw0)
      nlinarith [hAr.1]
    have hdw := radialMatchedVelocity_hasDerivAt n z hX hz r hrp
    rw [hdw.deriv]
    have he : 11/r*w r=11*radialVelocityRatio c A r := by
      dsimp only [w,radialVelocity]
      field_simp [hr0]
    rw [he]
    linarith [hc.1,hq.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCompactDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual deformation eigenvalues converge on every fixed exterior annulus. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_converging_exterior_deformation
    (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) (r : ℕ → ℝ) (r₀ : ℝ)
    (hr : Tendsto r atTop (nhds r₀)) (hr₀ : innerBoundaryRadius ≤ r₀)
    (hrmem : ∀ i, innerBoundaryRadius < r i)
    (hX : ∀ i, HasRadialExterior
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i))
      (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0) :
    let ν₀ := -2*radialShootingQ z₀
    let J₀ := radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀) (Real.log r₀)
    let ξ₀ := J₀.2/J₀.1
    let w := fun i => radialVelocity (6-2*radialShootingA (s i))
      (fun t => ‖radialMatchedProfile (s i) (z i) t‖)
    Tendsto (fun i => w i (r i)/r i) atTop
      (nhds (1/2+2/r₀^2*(ν₀.im+ξ₀.im))) ∧
    Tendsto (fun i => deriv (w i) (r i)) atTop
      (nhds (1/2-ξ₀.re-2/r₀^2*(ν₀.im+ξ₀.im)*(11+2*ν₀.re+2*ξ₀.re))) := by
  intro ν₀ J₀ ξ₀ w
  let N := fun i => s i+radialInnerShootingThreshold
  have hN : StrictMono N := fun i j hij => Nat.add_lt_add_right (hs hij) _
  let ν := fun i => radialShootingNu (N i) (z i)
  let Z := fun i => radialExteriorCanonical (ν i) (N i) (radialShootingM (z i))
    (Real.log innerBoundaryRadius)
  let ξ := fun i => (Z i (Real.log (r i))).2/(Z i (Real.log (r i))).1
  have hjet := radialShooting_converging_radius N hN z z₀ hz r r₀ hr hr₀
    (Eventually.of_forall (fun i => (hrmem i).le))
  obtain ⟨δ,ρ,hδ,_hδm,_hsmall,_hρ,_hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hn : J₀.1 ≠ 0 := norm_pos_iff.mp (hδ.trans (hlower (Real.log r₀)
    (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr₀)))
  have hξ : Tendsto ξ atTop (nhds ξ₀) := by
    simpa only [Pi.div_apply,ξ,Z,ν,ξ₀,J₀] using!
      hjet.snd_nhds.div hjet.fst_nhds hn
  have hν := radialShootingNu_subsequence_tendsto N hN z z₀ hz
  have hrpos : 0 < r₀ := lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hr₀
  have hscale : Tendsto (fun i => 2/(r i)^2) atTop (nhds (2/r₀^2)) := by
    simpa only [Pi.div_apply] using!
      (tendsto_const_nhds (x := (2 : ℝ))).div (hr.pow 2) (pow_ne_zero 2 hrpos.ne')
  have hνr := (Complex.continuous_re.tendsto ν₀).comp hν
  have hνi := (Complex.continuous_im.tendsto ν₀).comp hν
  have hξr := (Complex.continuous_re.tendsto ξ₀).comp hξ
  have hξi := (Complex.continuous_im.tendsto ξ₀).comp hξ
  have htan : Tendsto (fun i => 1/2+2/(r i)^2*((ν i).im+(ξ i).im))
      atTop (nhds (1/2+2/r₀^2*(ν₀.im+ξ₀.im))) := by
    simpa only [Function.comp_def,ν] using!
      (tendsto_const_nhds (x := (1/2 : ℝ))).add (hscale.mul (hνi.add hξi))
  have hrad : Tendsto (fun i => 1/2-(ξ i).re-
      2/(r i)^2*((ν i).im+(ξ i).im)*(11+2*(ν i).re+2*(ξ i).re)) atTop
      (nhds (1/2-ξ₀.re-2/r₀^2*(ν₀.im+ξ₀.im)*(11+2*ν₀.re+2*ξ₀.re))) := by
    simpa only [Function.comp_def,ν] using!
      ((tendsto_const_nhds (x := (1/2 : ℝ))).sub hξr).sub
        ((hscale.mul (hνi.add hξi)).mul
          (((tendsto_const_nhds (x := (11 : ℝ))).add (hνr.const_mul 2)).add
            (hξr.const_mul 2)))
  constructor
  · apply htan.congr'
    exact Eventually.of_forall (fun i =>
      (radialMatchedVelocity_logarithmic (s i) (z i) (hX i) (hmatch i) (r i) (hrmem i)).symm)
  · apply hrad.congr'
    exact Eventually.of_forall (fun i =>
      (radialMatchedDeformation_logarithmic (s i) (z i) (hX i) (hmatch i) (r i) (hrmem i)).symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive deformation of the actual free exterior on the certified parameter disk. -/

open Set Filter
namespace DefocusingNLS

theorem radialFreeVelocity_hasDerivAt (b r : ℝ) (hr : 0 < r)
    (hn : radialFreeRaw b r ≠ 0) :
    HasDerivAt (radialFreeVelocity b)
      (6-11/r*radialFreeVelocity b r-
        2*radialFreeVelocity b r*(radialFreeLog b r).re) r := by
  have hd := ((radial_riccati_components (radialFreeLog b) b r hr.ne'
    (radial_free_log_riccati b r hr hn)).2).const_mul 2
  have he : (fun t => 2*((radialFreeLog b t).im+t/4))=radialFreeVelocity b := by
    funext t
    dsimp [radialFreeVelocity]
    ring
  rw [he] at hd
  apply hd.congr_deriv
  dsimp [radialFreeVelocity]
  field_simp [hr.ne']
  ring

theorem radialFreeVelocity_deformation (w : RadialShootingDisk) :
    let b := radialShootingB w
    ∀ r, innerBoundaryRadius ≤ r →
      0 < radialFreeVelocity b r ∧ radialFreeVelocity b r/r < (543/1000 : ℝ) ∧
      (27/1000 : ℝ) ≤ deriv (radialFreeVelocity b) r := by
  intro b
  let R := radialShootingR w
  let Z := radialShootingZ w
  let u := fun r => (radialFreeLog b r).re
  let v := fun r => (radialFreeLog b r).im+r/4
  have hg := radialShooting_geometry w
  have hR : (3 : ℝ) ≤ R := hg.2.1
  have hRb : R < innerBoundaryRadius := by
    have hh := hg.2.2.2.2.2.1
    change (1/10000-1/100000000 : ℝ) ≤ innerBoundaryRadius-R at hh
    linarith
  have hZpos : 0 < Z := by
    have hh := (abs_le.mp (ProfileCertificate.disk_coordinates w).2).1
    dsimp [Z,radialShootingZ]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hh ⊢
    linarith
  have hRZ : R^2/4=Z := freeProfileRadius_sq hZpos.le
  have hraw (r : ℝ) (hr : R ≤ r) : radialFreeRaw b r ≠ 0 := by
    apply (ProfileCertificate.disk_free_exterior w (r^2/4) ?_).1
    change Z ≤ r^2/4
    nlinarith
  have hd (r : ℝ) (hr : R ≤ r) :=
    (radial_riccati_components (radialFreeLog b) b r (by linarith)
      (radial_free_log_riccati b r (by linarith) (hraw r hr))).2
  have hvR : 0 ≤ v R := by
    have hj := ProfileCertificate.diskProfile_bound w
    have him := (abs_le.mp (Complex.abs_re_le_norm (ProfileCertificate.freeProfileJ b Z))).1
    have he := (radialFreeLog_components_j b R (by linarith)).2
    rw [hRZ] at he
    change v R=R*((1/4 : ℝ)+(ProfileCertificate.freeProfileJ b Z).re/2) at he
    rw [he]
    have hh : 0 ≤ (1/4 : ℝ)+(ProfileCertificate.freeProfileJ b Z).re/2 := by
      change ‖ProfileCertificate.freeProfileJ b Z‖ < _ at hj
      linarith
    exact mul_nonneg (by linarith) hh
  have hv (r : ℝ) (hr : R ≤ r) : 0 ≤ v r := by
    apply radial_phase_nonneg u v R r
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) hvR
      (fun t ht => hd t ht.1) r ⟨hr,le_rfl⟩
  have hw : radialFreeVelocity b=fun r => 2*v r := by
    funext r
    dsimp [radialFreeVelocity,v]
    ring
  intro r hr
  have hRr : R < r := hRb.trans_le hr
  have hrp : 0 < r := by linarith
  have hvp : 0 < v r := by
    have hn := hv r hRr.le
    by_contra hh
    have hz : v r=0 := le_antisymm (le_of_not_gt hh) hn
    have hmin : IsLocalMin v r := by
      filter_upwards [Ioi_mem_nhds hRr] with t ht
      rw [hz]
      exact hv t ht.le
    have he := hmin.hasDerivAt_eq_zero (hd r hRr.le)
    change -(2*u r+11/r)*v r+3=0 at he
    rw [hz] at he
    norm_num at he
  have hj := (ProfileCertificate.disk_free_exterior w (r^2/4) (by
    change Z ≤ r^2/4
    nlinarith)).2.1
  change (ProfileCertificate.freeProfileJ b (r^2/4)).re < (43/1000 : ℝ) at hj
  have he := (radialFreeLog_components_j b r hrp).2
  change v r=r*((1/4 : ℝ)+(ProfileCertificate.freeProfileJ b (r^2/4)).re/2) at he
  have hvr : v r/r < (543/2000 : ℝ) := by
    rw [he,mul_div_cancel_left₀ _ hrp.ne']
    linarith
  have hu : u r ≤ 0 := radialFreeLog_nonpos_on_disk w r hr
  have huv : u r*v r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu hvp.le
  refine ⟨?_,?_,?_⟩
  · rw [hw]
    positivity
  · rw [hw,mul_div_assoc]
    linarith
  · rw [hw,((hd r hRr.le).const_mul 2).deriv]
    have halg : 2*(-(2*u r+11/r)*v r+3)=6-4*(u r*v r)-22*(v r/r) := by ring
    rw [halg]
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeDeformationJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identify the limiting canonical-jet deformation with the actual free velocity. -/

namespace DefocusingNLS

theorem radialFree_deformation_jet (b r : ℝ) (hr : 0 < r) (m : ℂ)
    (hn : (radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)).1 ≠ 0) :
    let ν := 2*Complex.I*(b : ℂ)
    let J := radialFreeSlowJet (-Complex.I*(b : ℂ)) m (Real.log r)
    let ξ := J.2/J.1
    radialFreeVelocity b r/r=1/2+2/r^2*(ν.im+ξ.im) ∧
      deriv (radialFreeVelocity b) r=
        1/2-ξ.re-2/r^2*(ν.im+ξ.im)*(11+2*ν.re+2*ξ.re) := by
  intro ν J ξ
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hJ : J.1 ≠ 0 := hn
  have he : (ν+ξ)/(r : ℂ)=radialFreeLog b r := by
    rw [← radialFreeSlow_physical_log b r hr m hn]
    change (ν+J.2/J.1)/(r : ℂ)=(ν*J.1+J.2)/((r : ℂ)*J.1)
    field_simp [hJ,hrC]
  have htan : radialFreeVelocity b r/r=1/2+2/r^2*(ν.im+ξ.im) := by
    unfold radialFreeVelocity
    rw [← he]
    simp only [Complex.div_ofReal_im,Complex.add_im]
    field_simp [hr.ne']
  have hν : ν.re=0 := by
    simp [ν,Complex.mul_re,Complex.mul_im]
  have hlog : (radialFreeLog b r).re=ξ.re/r := by
    rw [← he,Complex.div_ofReal_re,Complex.add_re,hν,zero_add]
  have harg : radialFreeSlowArgument (Real.log r)=freeRadialArgument r := by
    have he : Real.exp (2*Real.log r)=r^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log hr]
      ring
    simp only [radialFreeSlowArgument,freeRadialArgument,he]
  have hraw : radialFreeRaw b r ≠ 0 := by
    intro hz
    apply hn
    change m*((radialFreeSlowArgument (Real.log r))^(-Complex.I*(b : ℂ))*
      regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (radialFreeSlowArgument (Real.log r)))=0
    rw [harg]
    change regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (freeRadialArgument r)=0 at hz
    rw [hz,mul_zero,mul_zero]
  refine ⟨htan,?_⟩
  rw [(radialFreeVelocity_hasDerivAt b r hr hraw).deriv,hlog,hν]
  have hw : radialFreeVelocity b r=(1/2+2/r^2*(ν.im+ξ.im))*r :=
    (div_eq_iff hr.ne').1 htan
  rw [hw]
  field_simp [hr.ne']
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCompactFreeDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact exterior limits are the genuine free deformation field. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_converging_free_deformation
    (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (nhds z₀)) (r : ℕ → ℝ) (r₀ : ℝ)
    (hr : Tendsto r atTop (nhds r₀)) (hr₀ : innerBoundaryRadius ≤ r₀)
    (hrmem : ∀ i, innerBoundaryRadius < r i)
    (hX : ∀ i, HasRadialExterior
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i))
      (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0) :
    let b := radialShootingB (profileMatchingParameter z₀)
    let w := fun i => radialVelocity (6-2*radialShootingA (s i))
      (fun t => ‖radialMatchedProfile (s i) (z i) t‖)
    Tendsto (fun i => w i (r i)/r i) atTop (nhds (radialFreeVelocity b r₀/r₀)) ∧
    Tendsto (fun i => deriv (w i) (r i)) atTop
      (nhds (deriv (radialFreeVelocity b) r₀)) := by
  intro b w
  have hd := radialMatched_converging_exterior_deformation s hs z z₀ hz r r₀ hr hr₀
    hrmem hX hmatch
  obtain ⟨δ,ρ,hδ,_hδm,_hsmall,_hρ,_hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hn : (radialFreeSlowJet (-Complex.I*(b : ℂ)) (radialShootingM z₀)
      (Real.log r₀)).1 ≠ 0 := norm_pos_iff.mp (hδ.trans (hlower (Real.log r₀)
        (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr₀)))
  have he := radialFree_deformation_jet b r₀
    (lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hr₀) (radialShootingM z₀) hn
  have hν : -2*radialShootingQ z₀=2*Complex.I*(b : ℂ) := by
    dsimp [radialShootingQ,b]
    ring
  dsimp only at hd he
  rw [hν] at hd
  constructor
  · convert hd.1 using 1
    all_goals try with_reducible_and_instances rfl
    exact congrArg nhds he.1
  · convert hd.2 using 1
    all_goals try with_reducible_and_instances rfl
    exact congrArg nhds he.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformExteriorDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform positive deformation on the entire exterior, including bounded radii. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_uniform_exterior_deformation :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ r : ℝ, innerBoundaryRadius < r →
        c ≤ radialMatchedVelocity n z r/r ∧ c ≤ deriv (radialMatchedVelocity n z) r := by
  classical
  obtain ⟨R,N,hTail⟩ := radialMatched_uniform_tail_deformation
  let ε := fun k : ℕ => 1/((k : ℝ)+5)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε] <;> positivity
  have hεb (k : ℕ) : ε k ≤ (1/4 : ℝ) := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ)+5)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  by_contra h
  have hf (k M : ℕ) : ∃ n, M ≤ n ∧ N ≤ n ∧ ∃ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) ∧
      radialMatchingMap n z=0 ∧ ∃ r : ℝ, innerBoundaryRadius < r ∧ r ≤ (R : ℝ) ∧
        ¬ (ε k ≤ radialMatchedVelocity n z r/r ∧ ε k ≤ deriv (radialMatchedVelocity n z) r) := by
    by_contra hh
    apply h
    refine ⟨ε k,hε k,eventually_atTop.mpr ⟨max M N,?_⟩⟩
    intro n hn z hX hz r hr
    have hnM : M ≤ n := (le_max_left M N).trans hn
    have hnN : N ≤ n := (le_max_right M N).trans hn
    by_contra hb
    have hrR : r ≤ (R : ℝ) := by
      by_contra hhR
      have ht := hTail n hnN z hX hz r (le_of_not_ge hhR)
      exact hb ⟨(hεb k).trans ht.1,(hεb k).trans ht.2⟩
    exact hh ⟨n,hnM,hnN,z,hX,hz,r,hr,hrR,hb⟩
  choose f hf hN z hX hm r hr hrR hbad using hf
  let a : ℕ → ℕ := Nat.rec 0 (fun i b => f i b+1)
  let s : ℕ → ℕ := fun i => f i (a i)
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    have hh := hf (i+1) (a (i+1))
    change f i (a i) < f (i+1) (a (i+1))
    have ha : a (i+1)=f i (a i)+1 := rfl
    exact (show f i (a i) < a (i+1) by rw [ha]; omega).trans_le hh)
  let x : ℕ → ProfileMatchingBall × Icc innerBoundaryRadius (R : ℝ) := fun i =>
    (z i (a i),⟨r i (a i),⟨(hr i (a i)).le,hrR i (a i)⟩⟩)
  obtain ⟨x₀,σ,hσ,hx⟩ := CompactSpace.tendsto_subseq x
  have hzlim : Tendsto (fun i => z (σ i) (a (σ i))) atTop (nhds x₀.1) := hx.fst_nhds
  have hrlim : Tendsto (fun i => r (σ i) (a (σ i))) atTop (nhds (x₀.2 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx.snd_nhds
  have hd := radialMatched_converging_free_deformation (s ∘ σ) (hs.comp hσ)
    (fun i => z (σ i) (a (σ i))) x₀.1 hzlim
    (fun i => r (σ i) (a (σ i))) x₀.2 hrlim x₀.2.property.1
    (fun i => hr (σ i) (a (σ i))) (fun i => hX (σ i) (a (σ i)))
    (fun i => hm (σ i) (a (σ i)))
  have hfree := radialFreeVelocity_deformation (profileMatchingParameter x₀.1)
    x₀.2 x₀.2.property.1
  have hrpos : 0 < (x₀.2 : ℝ) :=
    lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) x₀.2.property.1
  have hpos1 := div_pos hfree.1 hrpos
  have hpos2 : 0 < deriv (radialFreeVelocity
      (radialShootingB (profileMatchingParameter x₀.1))) x₀.2 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ)<27/1000) hfree.2.2
  have heps : Tendsto (fun i => ε (σ i)) atTop (nhds 0) := by
    have hh : Tendsto (fun k : ℕ => (k : ℝ)+5) atTop atTop :=
      tendsto_atTop_add_const_right atTop (5 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [ε,one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hh).comp hσ.tendsto_atTop
  have hp1 := ((hd.1.sub heps).eventually (lt_mem_nhds (by simpa using hpos1)))
  have hp2 := ((hd.2.sub heps).eventually (lt_mem_nhds (by simpa using hpos2)))
  obtain ⟨i,hi1,hi2⟩ := (hp1.and hp2).exists
  change 0 < radialMatchedVelocity (f (σ i) (a (σ i))) (z (σ i) (a (σ i)))
    (r (σ i) (a (σ i)))/r (σ i) (a (σ i))-ε (σ i) at hi1
  change 0 < deriv (radialMatchedVelocity (f (σ i) (a (σ i))) (z (σ i) (a (σ i))))
    (r (σ i) (a (σ i)))-ε (σ i) at hi2
  apply hbad (σ i) (a (σ i))
  constructor <;> linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform positive radial deformation for the actual matched profiles. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_uniform_deformation :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ r : ℝ, 0 ≤ r →
        c ≤ deriv (radialMatchedVelocity n z) r ∧
        c ≤ radialVelocityRatio (6-2*radialShootingA n)
          (fun t => ‖radialMatchedProfile n z t‖) r := by
  obtain ⟨c,hc,hext⟩ := radialMatched_uniform_exterior_deformation
  refine ⟨min c (3/10),lt_min hc (by norm_num),?_⟩
  filter_upwards [hext] with n hn z hX hz r hr
  by_cases hi : r ≤ innerBoundaryRadius
  · have hh := radialMatched_inner_deformation n z hX hz r ⟨hr,hi⟩
    exact ⟨(min_le_right _ _).trans hh.1,(min_le_right _ _).trans hh.2⟩
  · have hrb : innerBoundaryRadius < r := lt_of_not_ge hi
    have hp : 0 < r := lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hrb.le
    have hh := hn z hX hz r hrb
    have hw : radialMatchedVelocity n z r/r=
        radialVelocityRatio (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖) r := by
      dsimp [radialMatchedVelocity,radialVelocity]
      exact mul_div_cancel_left₀ _ hp.ne'
    rw [hw] at hh
    exact ⟨(min_le_left _ _).trans hh.2,(min_le_left _ _).trans hh.1⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regularity of the actual radial velocity and its weighted derivative identity. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedVelocity_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (radialMatchedVelocity n z) (Icc 0 R) := by
  have hA := (radialMatchedProfile_differentiable n z hX hz).continuous.norm
  have hav := continuous_radialAverage _ (hA.pow 2)
  exact continuous_id.continuousOn.mul
    ((continuous_const.mul hav).continuousOn.div (hA.pow 2).continuousOn (by
      intro r hr
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (radialMatchedProfile_ne_zero n z hX r hr.1))))

theorem radialMatchedVelocity_differentiableAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ (radialMatchedVelocity n z) r := by
  have hA := (radialMatchedProfile_differentiable n z hX hz).continuous.norm
  have hdA := (((radialMatchedAmplitude_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  exact differentiableAt_id.mul
    (((differentiableAt_const _).mul
      (hasDerivAt_radialAverage _ (hA.pow 2) r hr.ne').differentiableAt).div
        (hdA.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (radialMatchedProfile_ne_zero n z hX r hr.le))))

theorem radialMassSlope_velocity (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialMassSlope n z r*radialMatchedVelocity n z r+
      radialMassDensity n z r*deriv (radialMatchedVelocity n z) r=
        (6-2*radialShootingA n)*radialMassDensity n z r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialMassSlope,radialMassDensity]
  · have h := (radialMassDensity_hasDerivAt n z hX hz r).mul
      (radialMatchedVelocity_differentiableAt n z hX hz r hp).hasDerivAt
    have hf := radialMassFlux_hasDerivAt n z hX hz r hp
    exact h.unique hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVirialEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted virial integration for the radial differential expression. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialDriftDensity_eq (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialDriftDensity n z r=radialMassDensity n z r*
      (deriv (radialMatchedVelocity n z) r-(6-2*radialShootingA n)/2) := by
  have h := radialMassSlope_velocity n z hX hz r hr
  unfold radialDriftDensity
  linarith

theorem radialDriftDensity_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (radialDriftDensity n z) (Icc 0 R) :=
  ((radialMassDensity_continuous n z hX hz).continuousOn.const_mul _).sub
    ((radialMassSlope_continuousOn n z hX hz R).mul
      (radialMatchedVelocity_continuousOn n z hX hz R))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarForms
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialScalarAction_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (q f : ℝ → ℝ)
    (hq : ContinuousOn q (Icc 0 R)) (hf : ContDiff ℝ 2 f) :
    ContinuousOn (radialScalarAction n z q f) (Icc 0 R) := by
  have hM := (radialMassDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have h1 := (hf.continuous_deriv (by norm_num)).continuousOn (s := Icc 0 R)
  have h2 := hf.deriv'.continuous_deriv_one.continuousOn (s := Icc 0 R)
  exact (((hM.mul h2).add ((radialMassSlope_continuousOn n z hX hz R).mul h1)).neg).add
    ((hM.mul hq).mul hf.continuous.continuousOn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialSpectralTest_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R s t : ℝ) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContinuousOn (radialSpectralTest n z s t f g) (Icc 0 R) :=
  ((hf.continuous.continuousOn.const_mul s).add (hg.continuous.continuousOn.const_mul t)).add
    ((radialMatchedVelocity_continuousOn n z hX hz R).mul
      (hf.continuous_deriv (by norm_num)).continuousOn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralCoercivity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialScalarForm_diag (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (q f : ℝ → ℝ) :
    radialScalarForm n z R q f f=
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2)+
      ∫ r in (0 : ℝ)..R, radialMassDensity n z r*q r*(f r)^2 := by
  unfold radialScalarForm
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro r _ <;> ring

theorem radialScalarForm_nonneg (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (hR : 0 ≤ R) (q f : ℝ → ℝ) (hq : ∀ r ∈ Icc 0 R, 0 ≤ q r) :
    0 ≤ radialScalarForm n z R q f f := by
  rw [radialScalarForm_diag]
  apply add_nonneg
  · apply intervalIntegral.integral_nonneg hR
    intro r hr
    have hr0 := hr.1
    unfold radialMassDensity
    positivity
  · apply intervalIntegral.integral_nonneg hR
    intro r hr
    have hr0 := hr.1
    have hqr := hq r hr
    unfold radialMassDensity
    positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGreenBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted Green integration retaining the outer boundary term. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_Green_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∫ r in (0 : ℝ)..R, g r*radialMassLaplacian n z f r)=
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*deriv g r*deriv f r)-
        radialMassDensity n z R*g R*deriv f R := by
  have hM := radialMassDensity_continuous n z hX hz
  have hS := radialMassSlope_continuousOn n z hX hz R
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h1 := hf.continuous_deriv (by norm_num)
  have h2 := hfd.continuous_deriv_one
  have hL : ContinuousOn (radialMassLaplacian n z f) (Icc 0 R) :=
    ((hM.continuousOn.mul h2.continuousOn).add (hS.mul h1.continuousOn)).neg
  have hAi : IntervalIntegrable (fun r => radialMassDensity n z r*deriv g r*deriv f r)
      MeasureTheory.volume 0 R := ((hM.mul hg.continuous_deriv_one).mul h1).intervalIntegrable
    (μ := MeasureTheory.volume) 0 R
  have hBi : IntervalIntegrable (fun r => g r*radialMassLaplacian n z f r)
      MeasureTheory.volume 0 R := (hg.continuous.continuousOn.mul hL).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hR
  have hder (r : ℝ) : HasDerivAt
      (fun t => radialMassDensity n z t*g t*deriv f t)
      (radialMassDensity n z r*deriv g r*deriv f r-g r*radialMassLaplacian n z f r) r := by
    have h := ((radialMassDensity_hasDerivAt n z hX hz r).mul
      (hg.differentiable (by norm_num) r).hasDerivAt).mul
      (hfd.differentiable (by norm_num) r).hasDerivAt
    apply h.congr_deriv
    unfold radialMassLaplacian
    simp only [Pi.mul_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hder r) (hAi.sub hBi)
  have hzero : radialMassDensity n z 0=0 := by simp [radialMassDensity]
  simp only [hzero,zero_mul,sub_zero] at he
  rw [intervalIntegral.integral_sub hAi hBi] at he
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTransportBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted transport integration retaining the outgoing outer trace. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_weighted_transport_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (q dq : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R)) (hdq : ContinuousOn dq (Icc 0 R))
    (hq' : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    2*(∫ r in (0 : ℝ)..R, radialMassFlux n z r*q r*f r*deriv f r)=
      radialMassFlux n z R*q R*(f R)^2-
      (6-2*radialShootingA n)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*q r*(f r)^2)-
      (∫ r in (0 : ℝ)..R, radialMassFlux n z r*dq r*(f r)^2) := by
  let A := fun r => radialMassDensity n z r*q r*(f r)^2
  let B := fun r => radialMassFlux n z r*q r*f r*deriv f r
  let C := fun r => radialMassFlux n z r*dq r*(f r)^2
  have hM := radialMassDensity_continuous n z hX hz
  have hF := radialMassFlux_continuousOn n z hX hz R
  have hfd := hf.continuous_deriv_one
  have hA : ContinuousOn A (Icc 0 R) := (hM.continuousOn.mul hq).mul
    (hf.continuous.pow 2).continuousOn
  have hB : ContinuousOn B (Icc 0 R) :=
    ((hF.mul hq).mul hf.continuous.continuousOn).mul hfd.continuousOn
  have hC : ContinuousOn C (Icc 0 R) := (hF.mul hdq).mul
    (hf.continuous.pow 2).continuousOn
  have hAi := hA.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hBi := hB.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hCi := hC.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hder (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt (fun t => radialMassFlux n z t*q t*(f t)^2)
        (((6-2*radialShootingA n)*A r+C r)+2*B r) r := by
    have h := ((radialMassFlux_hasDerivAt n z hX hz r hr.1).mul (hq' r hr)).mul
      (((hf.differentiable (by norm_num) r).hasDerivAt).pow 2)
    apply h.congr_deriv
    dsimp [A,B,C]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    ((hF.mul hq).mul (hf.continuous.pow 2).continuousOn) hder
    (((hAi.const_mul (6-2*radialShootingA n)).add hCi).add (hBi.const_mul 2))
  have hzero : radialMassFlux n z 0=0 := by simp [radialMassFlux,radialMassDensity]
  simp only [Pi.mul_apply,Pi.pow_apply,hzero,zero_mul,sub_zero] at he
  rw [intervalIntegral.integral_add ((hAi.const_mul _).add hCi) (hBi.const_mul 2),
    intervalIntegral.integral_add (hAi.const_mul _) hCi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  change 2*(∫ r in (0 : ℝ)..R, B r)=
    radialMassFlux n z R*q R*(f R)^2-
    (6-2*radialShootingA n)*(∫ r in (0 : ℝ)..R, A r)-(∫ r in (0 : ℝ)..R, C r)
  linarith

theorem radialMatched_transport_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    2*(∫ r in (0 : ℝ)..R, radialMassFlux n z r*f r*deriv f r)=
      radialMassFlux n z R*(f R)^2-
      (6-2*radialShootingA n)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*(f r)^2) := by
  have hh := radialMatched_weighted_transport_boundary n z hX hz R hR
    (fun _ => 1) (fun _ => 0) continuousOn_const continuousOn_const
    (fun r _ => hasDerivAt_const r 1) f hf
  simpa only [mul_one,mul_zero,zero_mul,intervalIntegral.integral_zero,sub_zero] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar energy identities with the precise outgoing boundary terms. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_virial_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (∫ r in (0 : ℝ)..R, radialMatchedVelocity n z r*deriv f r*
      radialMassLaplacian n z f r)=
        (∫ r in (0 : ℝ)..R, radialDriftDensity n z r*(deriv f r)^2)-
          (1/2)*radialMassFlux n z R*(deriv f R)^2 := by
  let B := fun r => radialMassFlux n z r*deriv f r*deriv (deriv f) r
  let C := fun r => radialMassSlope n z r*radialMatchedVelocity n z r*(deriv f r)^2
  let D := fun r => radialMassDensity n z r*(deriv f r)^2
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h1 := hd.continuous
  have h2 := hd.continuous_deriv_one
  have hBi : IntervalIntegrable B MeasureTheory.volume 0 R := (((radialMassFlux_continuousOn n z hX hz R).mul h1.continuousOn).mul
    h2.continuousOn).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hCi : IntervalIntegrable C MeasureTheory.volume 0 R := (((radialMassSlope_continuousOn n z hX hz R).mul
    (radialMatchedVelocity_continuousOn n z hX hz R)).mul
    (h1.pow 2).continuousOn).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hDi : IntervalIntegrable D MeasureTheory.volume 0 R := ((radialMassDensity_continuous n z hX hz).mul (h1.pow 2)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 R
  have hi (r : ℝ) : radialMatchedVelocity n z r*deriv f r*
      radialMassLaplacian n z f r= -B r-C r := by
    dsimp [B,C,radialMassLaplacian,radialMassFlux,radialMatchedVelocity]
    ring
  have ht := radialMatched_transport_boundary n z hX hz R hR (deriv f) hd
  change 2*(∫ r in (0 : ℝ)..R, B r)=radialMassFlux n z R*(deriv f R)^2-
    (6-2*radialShootingA n)*(∫ r in (0 : ℝ)..R, D r) at ht
  have he : (∫ r in (0 : ℝ)..R, radialDriftDensity n z r*(deriv f r)^2)=
      (6-2*radialShootingA n)/2*(∫ r in (0 : ℝ)..R, D r)-∫ r in (0 : ℝ)..R, C r := by
    have hh (r : ℝ) : radialDriftDensity n z r*(deriv f r)^2=
        (6-2*radialShootingA n)/2*D r-C r := by
      dsimp [radialDriftDensity,C,D]
      ring
    simp_rw [hh]
    rw [intervalIntegral.integral_sub (hDi.const_mul _) hCi,intervalIntegral.integral_const_mul]
  simp_rw [hi]
  have hsplit := intervalIntegral.integral_sub hBi.neg hCi
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at hsplit
  rw [hsplit,he]
  linarith

theorem radialScalarForm_Green_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (q f g : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R))
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∫ r in (0 : ℝ)..R, g r*radialScalarAction n z q f r)=
      radialScalarForm n z R q f g-radialMassDensity n z R*g R*deriv f R := by
  have hM := (radialMassDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hL := radialScalarAction_continuousOn n z hX hz R (fun _ => 0) f
    continuousOn_const hf
  have hLi : IntervalIntegrable (fun r => g r*radialMassLaplacian n z f r)
      MeasureTheory.volume 0 R := by
    have hh := (hg.continuous.continuousOn.mul hL).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hR
    change IntervalIntegrable (fun r => g r*radialScalarAction n z (fun _ => 0) f r)
      MeasureTheory.volume 0 R at hh
    simpa only [radialScalarAction,mul_zero,zero_mul,add_zero] using hh
  have hqi : IntervalIntegrable (fun r => radialMassDensity n z r*q r*f r*g r)
      MeasureTheory.volume 0 R := (((hM.mul hq).mul hf.continuous.continuousOn).mul
    hg.continuous.continuousOn).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have he (r : ℝ) : g r*radialScalarAction n z q f r=
      g r*radialMassLaplacian n z f r+radialMassDensity n z r*q r*f r*g r := by
    unfold radialScalarAction
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add hLi hqi,
    radialMatched_Green_boundary n z hX hz R hR f g hf hg]
  have hg' : (∫ r in (0 : ℝ)..R, radialMassDensity n z r*deriv g r*deriv f r)=
      ∫ r in (0 : ℝ)..R, radialMassDensity n z r*deriv f r*deriv g r := by
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [hg']
  unfold radialScalarForm
  ring

theorem radialScalarForm_transport_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (q dq f : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R))
    (hdq : ContinuousOn dq (Icc 0 R))
    (hq' : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r)
    (hf : ContDiff ℝ 2 f) :
    (∫ r in (0 : ℝ)..R, radialMatchedVelocity n z r*deriv f r*
      radialScalarAction n z q f r)=radialScalarVirial n z R q dq f+
        (1/2)*radialMassFlux n z R*(q R*(f R)^2-(deriv f R)^2) := by
  have hW := radialMatchedVelocity_continuousOn n z hX hz R
  have hL := radialScalarAction_continuousOn n z hX hz R (fun _ => 0) f continuousOn_const hf
  have h1 := (hf.continuous_deriv (by norm_num)).continuousOn (s := Icc 0 R)
  have hLi : IntervalIntegrable (fun r => radialMatchedVelocity n z r*deriv f r*
      radialMassLaplacian n z f r) MeasureTheory.volume 0 R := by
    have hh := ((hW.mul h1).mul hL).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
    change IntervalIntegrable (fun r => radialMatchedVelocity n z r*deriv f r*
      radialScalarAction n z (fun _ => 0) f r) MeasureTheory.volume 0 R at hh
    simpa only [radialScalarAction,mul_zero,zero_mul,add_zero] using hh
  have hqi : IntervalIntegrable (fun r => radialMassFlux n z r*q r*f r*deriv f r)
      MeasureTheory.volume 0 R :=
    ((((radialMassFlux_continuousOn n z hX hz R).mul hq).mul
      hf.continuous.continuousOn).mul h1).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have he (r : ℝ) : radialMatchedVelocity n z r*deriv f r*radialScalarAction n z q f r=
      radialMatchedVelocity n z r*deriv f r*radialMassLaplacian n z f r+
        radialMassFlux n z r*q r*f r*deriv f r := by
    dsimp [radialScalarAction,radialMassFlux,radialMatchedVelocity]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add hLi hqi,radialMatched_virial_boundary n z hX hz R hR f hf]
  have ht := radialMatched_weighted_transport_boundary n z hX hz R hR q dq hq hdq hq'
    f (hf.of_le (by norm_num))
  unfold radialScalarVirial
  nlinarith

theorem radialScalarForm_spectralTest_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R s t : ℝ) (hR : 0 ≤ R)
    (q dq f g : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R))
    (hdq : ContinuousOn dq (Icc 0 R))
    (hq' : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∫ r in (0 : ℝ)..R, radialSpectralTest n z s t f g r*radialScalarAction n z q f r)=
      s*radialScalarForm n z R q f f+t*radialScalarForm n z R q f g+
        radialScalarVirial n z R q dq f+radialSpectralBoundary n z R s t q f g := by
  let A := radialScalarAction n z q f
  have hA : ContinuousOn A (Icc 0 R) := radialScalarAction_continuousOn n z hX hz R q f hq hf
  have hFi : IntervalIntegrable (fun r => f r*A r) MeasureTheory.volume 0 R :=
    (hf.continuous.continuousOn.mul hA).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hGi : IntervalIntegrable (fun r => g r*A r) MeasureTheory.volume 0 R :=
    (hg.continuous.continuousOn.mul hA).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hWi : IntervalIntegrable (fun r => radialMatchedVelocity n z r*deriv f r*A r)
      MeasureTheory.volume 0 R :=
    (((radialMatchedVelocity_continuousOn n z hX hz R).mul
      (hf.continuous_deriv (by norm_num)).continuousOn).mul hA).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) hR
  have he (r : ℝ) : radialSpectralTest n z s t f g r*A r=
      (s*(f r*A r)+t*(g r*A r))+radialMatchedVelocity n z r*deriv f r*A r := by
    unfold radialSpectralTest
    ring
  change (∫ r in (0 : ℝ)..R, radialSpectralTest n z s t f g r*A r)=_
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hFi.const_mul s).add (hGi.const_mul t)) hWi,
    intervalIntegral.integral_add (hFi.const_mul s) (hGi.const_mul t),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change s*(∫ r in (0 : ℝ)..R, f r*radialScalarAction n z q f r)+
    t*(∫ r in (0 : ℝ)..R, g r*radialScalarAction n z q f r)+
    (∫ r in (0 : ℝ)..R, radialMatchedVelocity n z r*deriv f r*radialScalarAction n z q f r)=_
  rw [radialScalarForm_Green_boundary n z hX hz R hR q f f hq hf (hf.of_le (by norm_num)),
    radialScalarForm_Green_boundary n z hX hz R hR q f g hq hf hg,
    radialScalarForm_transport_boundary n z hX hz R hR q dq f hq hdq hq' hf]
  unfold radialSpectralBoundary
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularDensity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regular weighted angular coefficients at the radial origin. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialAngularDensity_continuous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) : Continuous (radialAngularDensity n z) := by
  exact (continuous_id.pow 9).mul
    ((radialMatchedProfile_differentiable n z hX hz).continuous.norm.pow 2)

theorem radialAngularDensity_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) :
    HasDerivAt (radialAngularDensity n z) (radialAngularSlope n z r) r := by
  have h := ((hasDerivAt_id r).pow 9).mul
    (radialComplexNormSq_hasDerivAt (radialMatchedProfile n z) r
      (radialMatchedProfile_differentiable n z hX hz r))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [radialAngularDensity,Pi.mul_apply,Pi.pow_apply,id_eq,Complex.sq_norm]
  · simp only [radialAngularSlope,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one,
      Complex.sq_norm]
    ring

theorem radialMatchedVelocityRatio_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (radialMatchedVelocityRatio n z) (Icc 0 R) := by
  have hA := (radialMatchedProfile_differentiable n z hX hz).continuous.norm
  exact ((continuous_const.mul (continuous_radialAverage _ (hA.pow 2))).continuousOn.div
    (hA.pow 2).continuousOn (by
      intro r hr
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (radialMatchedProfile_ne_zero n z hX r hr.1))))

theorem radialMatchedVelocity_eq_mul_ratio (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) :
    radialMatchedVelocity n z r=r*radialMatchedVelocityRatio n z r := rfl

theorem radialAngularFlux_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t => radialAngularDensity n z t*radialMatchedVelocity n z t)
      ((6-2*radialShootingA n-2*radialMatchedVelocityRatio n z r)*radialAngularDensity n z r) r := by
  have h := (radialAngularDensity_hasDerivAt n z hX hz r).mul
    (radialMatchedVelocity_differentiableAt n z hX hz r hr).hasDerivAt
  apply h.congr_deriv
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  have hM := radialMassSlope_velocity n z hX hz r hr.le
  have hK : r^2*radialAngularDensity n z r=radialMassDensity n z r := by
    unfold radialAngularDensity radialMassDensity
    ring
  have hS : r^2*radialAngularSlope n z r=
      radialMassSlope n z r-2*r*radialAngularDensity n z r := by
    unfold radialAngularSlope radialMassSlope radialAngularDensity
    ring
  calc
    r^2*(radialAngularSlope n z r*radialMatchedVelocity n z r+
        radialAngularDensity n z r*deriv (radialMatchedVelocity n z) r) =
        (r^2*radialAngularSlope n z r)*radialMatchedVelocity n z r+
        (r^2*radialAngularDensity n z r)*deriv (radialMatchedVelocity n z) r := by ring
    _ = (6-2*radialShootingA n)*radialMassDensity n z r-
        2*r*radialAngularDensity n z r*radialMatchedVelocity n z r := by
      rw [hS,hK]
      linear_combination hM
    _ = r^2*((6-2*radialShootingA n-2*radialMatchedVelocityRatio n z r)*
        radialAngularDensity n z r) := by
      rw [← hK,radialMatchedVelocity_eq_mul_ratio]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularTransport
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Angular potential transport, written with the regular density r^9 |Q|². -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialAngular_transport (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    2*(∫ r in (0 : ℝ)..R, radialAngularDensity n z r*radialMatchedVelocity n z r*f r*deriv f r)=
      radialAngularDensity n z R*radialMatchedVelocity n z R*(f R)^2-
      (6-2*radialShootingA n)*(∫ r in (0 : ℝ)..R, radialAngularDensity n z r*(f r)^2)+
      2*(∫ r in (0 : ℝ)..R,
        radialMatchedVelocityRatio n z r*radialAngularDensity n z r*(f r)^2) := by
  let A := fun r => radialAngularDensity n z r*(f r)^2
  let B := fun r => radialAngularDensity n z r*radialMatchedVelocity n z r*f r*deriv f r
  let C := fun r => radialMatchedVelocityRatio n z r*radialAngularDensity n z r*(f r)^2
  have hK := radialAngularDensity_continuous n z hX hz
  have hW := radialMatchedVelocity_continuousOn n z hX hz R
  have hv := radialMatchedVelocityRatio_continuousOn n z hX hz R
  have hA : Continuous A := hK.mul (hf.continuous.pow 2)
  have hB : ContinuousOn B (Icc 0 R) :=
    ((hK.continuousOn.mul hW).mul hf.continuous.continuousOn).mul hf.continuous_deriv_one.continuousOn
  have hC : ContinuousOn C (Icc 0 R) :=
    (hv.mul hK.continuousOn).mul (hf.continuous.pow 2).continuousOn
  have hAi := hA.intervalIntegrable (μ := MeasureTheory.volume) 0 R
  have hBi := hB.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hCi := hC.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hder (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt (fun t => radialAngularDensity n z t*radialMatchedVelocity n z t*(f t)^2)
        ((6-2*radialShootingA n)*A r-2*C r+2*B r) r := by
    have h := (radialAngularFlux_hasDerivAt n z hX hz r hr.1).mul
      (((hf.differentiable (by norm_num) r).hasDerivAt).pow 2)
    apply h.congr_deriv
    dsimp [A,B,C]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    ((hK.continuousOn.mul hW).mul (hf.continuous.pow 2).continuousOn) hder
    (((hAi.const_mul (6-2*radialShootingA n)).sub (hCi.const_mul 2)).add (hBi.const_mul 2))
  simp only [Pi.mul_apply,Pi.pow_apply,radialAngularDensity,zero_pow (by norm_num : (9 : ℕ)≠0),zero_mul,sub_zero] at he
  rw [intervalIntegral.integral_add ((hAi.const_mul _).sub (hCi.const_mul 2)) (hBi.const_mul 2),
    intervalIntegral.integral_sub (hAi.const_mul _) (hCi.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  change 2*(∫ r in (0 : ℝ)..R, B r)=
    radialAngularDensity n z R*radialMatchedVelocity n z R*(f R)^2-
      (6-2*radialShootingA n)*(∫ r in (0 : ℝ)..R, A r)+
        2*(∫ r in (0 : ℝ)..R, C r)
  dsimp only [radialAngularDensity]
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularForms
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular part of the radial spectral form and its exact testing identity. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialAngularForm_diag (n : ℕ) (z : ProfileMatchingBall) (R : ℝ) (f : ℝ → ℝ) :
    radialAngularForm n z R f f=∫ r in (0 : ℝ)..R, radialAngularDensity n z r*(f r)^2 := by
  unfold radialAngularForm
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem radialAngularForm_nonneg (n : ℕ) (z : ProfileMatchingBall) (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) : 0 ≤ radialAngularForm n z R f f := by
  rw [radialAngularForm_diag]
  apply intervalIntegral.integral_nonneg hR
  intro r hr
  have hr0 := hr.1
  unfold radialAngularDensity
  positivity

theorem radialAngularForm_spectralTest (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R s t : ℝ) (hR : 0 ≤ R)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    (∫ r in (0 : ℝ)..R,
      radialSpectralTest n z s t f g r*radialAngularDensity n z r*f r)=
      s*radialAngularForm n z R f f+t*radialAngularForm n z R f g+
        radialAngularVirial n z R f+radialAngularBoundary n z R f := by
  have hK := radialAngularDensity_continuous n z hX hz
  have hW := radialMatchedVelocity_continuousOn n z hX hz R
  have hA : IntervalIntegrable (fun r => radialAngularDensity n z r*f r*f r)
      MeasureTheory.volume 0 R := ((hK.mul hf.continuous).mul hf.continuous).intervalIntegrable 0 R
  have hB : IntervalIntegrable (fun r => radialAngularDensity n z r*f r*g r)
      MeasureTheory.volume 0 R := ((hK.mul hf.continuous).mul hg).intervalIntegrable 0 R
  have hC : IntervalIntegrable (fun r =>
      radialAngularDensity n z r*radialMatchedVelocity n z r*f r*deriv f r)
      MeasureTheory.volume 0 R :=
    (((hK.continuousOn.mul hW).mul hf.continuous.continuousOn).mul
      hf.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc hR
  have he : (∫ r in (0 : ℝ)..R,
      radialSpectralTest n z s t f g r*radialAngularDensity n z r*f r)=
      s*radialAngularForm n z R f f+t*radialAngularForm n z R f g+
        ∫ r in (0 : ℝ)..R, radialAngularDensity n z r*radialMatchedVelocity n z r*f r*deriv f r := by
    calc
      _ = ∫ r in (0 : ℝ)..R,
          (s*(radialAngularDensity n z r*f r*f r)+t*(radialAngularDensity n z r*f r*g r))+
            radialAngularDensity n z r*radialMatchedVelocity n z r*f r*deriv f r := by
        apply intervalIntegral.integral_congr
        intro r _
        unfold radialSpectralTest
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hA.const_mul s).add (hB.const_mul t)) hC,
          intervalIntegral.integral_add (hA.const_mul s) (hB.const_mul t),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
        rfl
  have ht := radialAngular_transport n z hX hz R hR f hf
  rw [he]
  unfold radialAngularVirial radialAngularBoundary
  rw [radialAngularForm_diag]
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularScalar
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialAngularScalarAction_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η R : ℝ) (q f : ℝ → ℝ)
    (hq : ContinuousOn q (Icc 0 R)) (hf : ContDiff ℝ 2 f) :
    ContinuousOn (radialAngularScalarAction n z η q f) (Icc 0 R) := by
  exact (radialScalarAction_continuousOn n z hX hz R q f hq hf).add
    (((radialAngularDensity_continuous n z hX hz).const_mul η).mul hf.continuous).continuousOn

theorem radialAngularScalarForm_spectralTest_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η R s t : ℝ) (hR : 0 ≤ R)
    (q dq f g : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R))
    (hdq : ContinuousOn dq (Icc 0 R)) (hq' : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    (∫ r in (0 : ℝ)..R,
      radialSpectralTest n z s t f g r*radialAngularScalarAction n z η q f r)=
      s*radialAngularScalarForm n z η R q f f+t*radialAngularScalarForm n z η R q f g+
        radialAngularScalarVirial n z η R q dq f+
          radialAngularScalarBoundary n z η R s t q f g := by
  have hT := radialSpectralTest_continuousOn n z hX hz R s t f g hf hg
  have hAi : IntervalIntegrable (fun r =>
      radialSpectralTest n z s t f g r*radialScalarAction n z q f r)
      MeasureTheory.volume 0 R :=
    (hT.mul (radialScalarAction_continuousOn n z hX hz R q f hq hf)).intervalIntegrable_of_Icc hR
  have hKi : IntervalIntegrable (fun r =>
      radialSpectralTest n z s t f g r*radialAngularDensity n z r*f r)
      MeasureTheory.volume 0 R :=
    ((hT.mul (radialAngularDensity_continuous n z hX hz).continuousOn).mul
      hf.continuous.continuousOn).intervalIntegrable_of_Icc hR
  have he : (∫ r in (0 : ℝ)..R,
      radialSpectralTest n z s t f g r*radialAngularScalarAction n z η q f r)=
      (∫ r in (0 : ℝ)..R, radialSpectralTest n z s t f g r*radialScalarAction n z q f r)+
      η*(∫ r in (0 : ℝ)..R, radialSpectralTest n z s t f g r*radialAngularDensity n z r*f r) := by
    calc
      _ = ∫ r in (0 : ℝ)..R,
          radialSpectralTest n z s t f g r*radialScalarAction n z q f r+
            η*(radialSpectralTest n z s t f g r*radialAngularDensity n z r*f r) := by
        apply intervalIntegral.integral_congr
        intro r _
        unfold radialAngularScalarAction
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add hAi (hKi.const_mul η),intervalIntegral.integral_const_mul]
  rw [he,radialScalarForm_spectralTest_boundary n z hX hz R s t hR q dq f g hq hdq hq' hf hg,
    radialAngularForm_spectralTest n z hX hz R s t hR f g (hf.of_le (by norm_num)) hg.continuous]
  unfold radialAngularScalarForm radialAngularScalarVirial radialAngularScalarBoundary
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularScalarEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coercivity and zero-energy consequences for the full angular scalar form. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialAngularScalarForm_nonneg (n : ℕ) (z : ProfileMatchingBall) (η R : ℝ)
    (hη : 0 ≤ η) (hR : 0 ≤ R) (q f : ℝ → ℝ) (hq : ∀ r ∈ Icc 0 R, 0 ≤ q r) :
    0 ≤ radialAngularScalarForm n z η R q f f :=
  add_nonneg (radialScalarForm_nonneg n z R hR q f hq)
    (mul_nonneg hη (radialAngularForm_nonneg n z R hR f))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialHardyBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The uniform Hardy inequality with its outgoing boundary trace retained. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem radialHardyInequality_boundary (a R : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    16*(∫ r in (0 : ℝ)..R, r^9*radialHardyWeight a r*(f r)^2) ≤
      (∫ r in (0 : ℝ)..R, r^11*radialHardyWeight a r*(deriv f r)^2)+
        4*radialHardyFlux a R*(f R)^2 := by
  let A : ℝ → ℝ := fun r => r^9*radialHardyWeight a r*(f r)^2
  let B : ℝ → ℝ := fun r => r^11*radialHardyWeight a r*(deriv f r)^2
  let C : ℝ → ℝ := fun r => radialHardyFlux a r*f r*deriv f r
  let D : ℝ → ℝ := fun r => deriv (radialHardyFlux a) r*(f r)^2
  have hρ := radialHardyWeight_continuous a
  have hfd := hf.continuous_deriv_one
  have hwd := radialHardyFlux_deriv_continuous a
  have hw : Continuous (radialHardyFlux a) := by
    unfold radialHardyFlux
    fun_prop
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hAi := hA.intervalIntegrable (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := R)
  have hBi := hB.intervalIntegrable (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := R)
  have hCi := hC.intervalIntegrable (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := R)
  have hDi := hD.intervalIntegrable (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := R)
  have hboundary : (∫ r in (0 : ℝ)..R, D r+2*C r)=radialHardyFlux a R*(f R)^2 := by
    have hder (r : ℝ) : HasDerivAt (fun t => radialHardyFlux a t*(f t)^2)
        (D r+2*C r) r := by
      have hh := (radialHardyFlux_hasDerivAt a r).mul
        (((hf.differentiable (by norm_num) r).hasDerivAt).pow 2)
      apply hh.congr_deriv
      dsimp [D,C]
      rw [(radialHardyFlux_hasDerivAt a r).deriv]
      norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hder r) (hDi.add (hCi.const_mul 2))
    simpa only [radialHardyFlux_zero,zero_mul,sub_zero] using he
  have hboundary' : (∫ r in (0 : ℝ)..R, D r)+2*(∫ r in (0 : ℝ)..R, C r)=radialHardyFlux a R*(f R)^2 := by
    rw [intervalIntegral.integral_add hDi (hCi.const_mul 2),
      intervalIntegral.integral_const_mul] at hboundary
    exact hboundary
  have hmono : 8*(∫ r in (0 : ℝ)..R, A r) ≤ ∫ r in (0 : ℝ)..R, D r := by
    have hm := intervalIntegral.integral_mono_on hR (hAi.const_mul 8) hDi
      (fun r hr => show 8*A r ≤ D r from by
        dsimp [A,D]
        have hh := mul_le_mul_of_nonneg_right (radialHardyFlux_deriv_lower a r ha ha1 hr.1)
          (sq_nonneg (f r))
        nlinarith [hh])
    simpa only [intervalIntegral.integral_const_mul] using hm
  have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..R, (B r+8*C r)+16*A r := by
    apply intervalIntegral.integral_nonneg hR
    intro r hr
    have hh := mul_nonneg
      (mul_nonneg (pow_nonneg hr.1 9) (radialHardyWeight_pos a r).le)
      (sq_nonneg (r*deriv f r+4*f r))
    dsimp [A,B,C,radialHardyFlux]
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ring
  rw [intervalIntegral.integral_add (hBi.add (hCi.const_mul 8)) (hAi.const_mul 16),
    intervalIntegral.integral_add hBi (hCi.const_mul 8),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hnonneg
  change 16*(∫ r in (0 : ℝ)..R, A r) ≤
    (∫ r in (0 : ℝ)..R, B r)+4*radialHardyFlux a R*(f R)^2
  linarith


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralPressureCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Calculus facts for the actual pressure coefficient in the spectral equation. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialSpectralPressure_continuous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) : Continuous (radialSpectralPressure n z) := by
  exact (((radialMatchedProfile_differentiable n z hX hz).continuous.norm).pow _).div_const _

theorem radialSpectralPressure_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) :
    HasDerivAt (radialSpectralPressure n z) (deriv (radialSpectralPressure n z) r) r := by
  exact (radialPressure_hasDerivAt _ _ _ r
    (radialMatchedProfile_differentiable n z hX hz r)).differentiableAt.hasDerivAt

theorem radialSpectralPressure_deriv_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (deriv (radialSpectralPressure n z)) (Icc 0 R) := by
  exact radialPressure_deriv_continuousOn _ _ _ _
    (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
    (radialMatchedProfile_derivative_continuousOn n z hX hz R)
    (fun r _ => radialMatchedProfile_differentiable n z hX hz r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Liouville transform used at unbounded spectral parameters. -/

open Set Filter Topology
namespace DefocusingNLS

theorem homogeneousSpectralLocalizationFactor_norm (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r‖ = r ^ (11 / 2 : ℝ) := by
  rw [homogeneousSpectralLocalizationFactor, Complex.norm_exp, Real.rpow_def_of_pos hr]
  congr 1
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_re, pow_two]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEscapeRatio
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! If angular degree plus frequency escapes while their angular ratio stays
bounded, the frequency itself escapes. The alternative is Case I. -/

open Filter Topology
namespace DefocusingNLS

theorem spectral_bounded_ratio_frequency_growth (ell : ℕ → ℕ) (omega : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ omega i)
    (hratio : ∀ i, ((ell i : ℝ)*(ell i+10))/(1+omega i) ≤ C)
    (hescape : Tendsto (fun i => (ell i : ℝ)+omega i) atTop atTop) :
    Tendsto omega atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hescape.eventually (eventually_ge_atTop (C+(C+1)*b))] with i hi
  have hden : 0 < 1+omega i := by linarith [hw i]
  have hh := (div_le_iff₀ hden).mp (hratio i)
  have hn : 0 ≤ (ell i : ℝ) := Nat.cast_nonneg _
  have hcoeff : 0 < C+1 := by linarith
  nlinarith [sq_nonneg (ell i : ℝ)]

theorem spectral_bounded_ratio_caseII (ell : ℕ → ℕ) (omega : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hw : Tendsto omega atTop atTop)
    (hratio : ∀ i, ((ell i : ℝ)*(ell i+10))/(1+omega i) ≤ C) :
    ∀ᶠ i in atTop, (ell i : ℝ)*(ell i+10)+99/4 ≤ (2*C+25)*omega i := by
  filter_upwards [hw.eventually (eventually_ge_atTop 1)] with i hi
  have hden : 0 < 1+omega i := by linarith
  have hh := (div_le_iff₀ hden).mp (hratio i)
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeCoordinateEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact value energy and two-sided derivative estimates for the actual
physical/gauge coordinate map. -/

namespace DefocusingNLS

theorem spectralCoordinateEnergy_nonneg (x : ℂ × ℂ) : 0 ≤ spectralCoordinateEnergy x := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem spectralGaugeColumns_apply (Q : ℂ) (x : ℂ × ℂ) :
    spectralGaugeColumns Q x = (Q*(x.1+Complex.I*x.2),star Q*(x.1-Complex.I*x.2)) := by
  apply Prod.ext <;> simp [spectralGaugeColumns,spectralTwoColumns] <;> ring

theorem spectralGaugeColumns_energy (Q : ℂ) (x : ℂ × ℂ) :
    spectralCoordinateEnergy (spectralGaugeColumns Q x) = 2*‖Q‖^2*spectralCoordinateEnergy x := by
  rw [spectralGaugeColumns_apply]
  simp only [spectralCoordinateEnergy,norm_mul,norm_star,mul_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

private theorem norm_add_sq (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem spectralCoordinateEnergy_add_le (x y : ℂ × ℂ) :
    spectralCoordinateEnergy (x+y) ≤ 2*spectralCoordinateEnergy x+2*spectralCoordinateEnergy y := by
  have h1 := norm_add_sq x.1 y.1
  have h2 := norm_add_sq x.2 y.2
  dsimp only [spectralCoordinateEnergy,Prod.fst_add,Prod.snd_add]
  linarith

theorem spectralCoordinateEnergy_sub_le (x y : ℂ × ℂ) :
    spectralCoordinateEnergy (x-y) ≤ 2*spectralCoordinateEnergy x+2*spectralCoordinateEnergy y := by
  have h := spectralCoordinateEnergy_add_le x (-y)
  simpa only [sub_eq_add_neg,spectralCoordinateEnergy,Prod.fst_neg,Prod.snd_neg,norm_neg] using h

theorem spectralGaugeColumns_derivative_upper (Q dQ : ℂ) (x dx : ℂ × ℂ) :
    spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x) ≤
      4*‖Q‖^2*spectralCoordinateEnergy dx+4*‖dQ‖^2*spectralCoordinateEnergy x := by
  have h := spectralCoordinateEnergy_add_le (spectralGaugeColumns Q dx) (spectralGaugeColumns dQ x)
  rw [spectralGaugeColumns_energy,spectralGaugeColumns_energy] at h
  nlinarith only [h]

theorem spectralGaugeColumns_derivative_lower (Q dQ : ℂ) (x dx : ℂ × ℂ) :
    ‖Q‖^2*spectralCoordinateEnergy dx ≤
      spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)+
        2*‖dQ‖^2*spectralCoordinateEnergy x := by
  have h := spectralCoordinateEnergy_sub_le
    (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x) (spectralGaugeColumns dQ x)
  rw [add_sub_cancel_right,spectralGaugeColumns_energy,spectralGaugeColumns_energy] at h
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeEnergyComparison
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-ball norm comparison needs only a positive profile mass and
the uniform profile derivative bound. The angular term is included. -/

namespace DefocusingNLS

theorem spectralGauge_energy_comparison (Q dQ : ℂ) (x dx : ℂ × ℂ) (c D tau : ℝ)
    (hc : 0 < c) (hm : c ≤ ‖Q‖^2) (hdQ : ‖dQ‖ ≤ D) (htau : 0 ≤ tau) :
    let X := (1+tau)*spectralCoordinateEnergy x+spectralCoordinateEnergy dx
    let V := (1+tau)*spectralCoordinateEnergy (spectralGaugeColumns Q x)+
      spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)
    V ≤ (4+4*D^2/c)*(‖Q‖^2*X) ∧ ‖Q‖^2*X ≤ (1+D^2/c)*V := by
  intro X V
  let K := D^2/c
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have hd : ‖dQ‖^2 ≤ D^2 := pow_le_pow_left₀ (norm_nonneg _) hdQ 2
  have hmu : 0 ≤ ‖Q‖^2 := sq_nonneg _
  have hKm : D^2 ≤ K*‖Q‖^2 := by
    calc
      _ = K*c := by dsimp only [K]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hK
  have hx := spectralCoordinateEnergy_nonneg x
  have hdx := spectralCoordinateEnergy_nonneg dx
  have hvx := spectralCoordinateEnergy_nonneg (spectralGaugeColumns Q x)
  have hvd := spectralCoordinateEnergy_nonneg (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)
  have hv := spectralGaugeColumns_energy Q x
  have hupper := spectralGaugeColumns_derivative_upper Q dQ x dx
  have hlower := spectralGaugeColumns_derivative_lower Q dQ x dx
  have hEx : spectralCoordinateEnergy x ≤ X := by dsimp only [X] <;> nlinarith
  have hprod : ‖dQ‖^2*spectralCoordinateEnergy x ≤ K*‖Q‖^2*X :=
    mul_le_mul (hd.trans hKm) hEx hx (mul_nonneg hK hmu)
  constructor
  · have hcoeff : 4+4*D^2/c = 4+4*K := by dsimp only [K] <;> ring
    rw [hcoeff]
    have hp : 0 ≤ ‖Q‖^2*((1+tau)*spectralCoordinateEnergy x) := by positivity
    calc
      V ≤ 2*‖Q‖^2*((1+tau)*spectralCoordinateEnergy x)+
          4*‖Q‖^2*spectralCoordinateEnergy dx+4*‖dQ‖^2*spectralCoordinateEnergy x := by
        dsimp only [V]
        rw [hv]
        nlinarith only [hupper]
      _ ≤ 4*(‖Q‖^2*X)+4*‖dQ‖^2*spectralCoordinateEnergy x := by
        dsimp only [X]
        nlinarith only [hp]
      _ ≤ (4+4*K)*(‖Q‖^2*X) := by nlinarith only [hprod]
  · change ‖Q‖^2*X ≤ (1+K)*V
    have hprod' := mul_le_mul_of_nonneg_right (hd.trans hKm) hx
    have hsmall : ‖Q‖^2*spectralCoordinateEnergy dx ≤
        spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)+
          K*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by
      rw [hv]
      nlinarith only [hlower,hprod']
    have hterm : 0 ≤ K*(tau*spectralCoordinateEnergy (spectralGaugeColumns Q x)) := by positivity
    have hterm' : 0 ≤ K*spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x) :=
      mul_nonneg hK hvd
    have hweight : 0 ≤ (1+tau)*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by positivity
    calc
      ‖Q‖^2*X = (1+tau)/2*spectralCoordinateEnergy (spectralGaugeColumns Q x)+
          ‖Q‖^2*spectralCoordinateEnergy dx := by rw [hv]; dsimp only [X] <;> ring
      _ ≤ (1+tau)/2*spectralCoordinateEnergy (spectralGaugeColumns Q x)+
          spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x)+
          K*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by linarith only [hsmall]
      _ ≤ (1+K)*V := by
        dsimp only [V]
        nlinarith only [hterm,hterm',hweight]

theorem spectralGauge_weighted_energy_le (Q dQ : ℂ) (x dx : ℂ × ℂ) (c D w v : ℝ)
    (hc : 0 < c) (hm : c ≤ ‖Q‖^2) (hdQ : ‖dQ‖ ≤ D) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    w*‖Q‖^2*(spectralCoordinateEnergy x+spectralCoordinateEnergy dx)+
        v*‖Q‖^2*spectralCoordinateEnergy x ≤
      (1+D^2/c)*(w*(spectralCoordinateEnergy (spectralGaugeColumns Q x)+
        spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x))+
        v*spectralCoordinateEnergy (spectralGaugeColumns Q x)) := by
  have hbase := (spectralGauge_energy_comparison Q dQ x dx c D 0 hc hm hdQ le_rfl).2
  simp only [add_zero,one_mul] at hbase
  have hvalue : ‖Q‖^2*spectralCoordinateEnergy x ≤
      (1+D^2/c)*spectralCoordinateEnergy (spectralGaugeColumns Q x) := by
    rw [spectralGaugeColumns_energy]
    have hp : 0 ≤ ‖Q‖^2*spectralCoordinateEnergy x :=
      mul_nonneg (sq_nonneg _) (spectralCoordinateEnergy_nonneg _)
    have hk : 0 ≤ D^2/c := by positivity
    nlinarith [mul_nonneg hk hp]
  have h1 := mul_le_mul_of_nonneg_left hbase hw
  have h2 := mul_le_mul_of_nonneg_left hvalue hv
  nlinarith only [h1,h2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeJetIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical-to-gauge value identity differentiates to the same column map. -/

namespace DefocusingNLS

theorem spectralGauge_jet_identity (Q f g F G : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r)
    (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t)) :
    spectralGaugeColumns (Q r) (f r,g r)=(F r,G r) ∧
      spectralGaugeColumns (Q r) (deriv f r,deriv g r)+
        spectralGaugeColumns (deriv Q r) (f r,g r)=(deriv F r,deriv G r) := by
  have hF : (fun t => Q t*(f t+Complex.I*g t))=F :=
    funext (fun t => congrArg Prod.fst (hp t))
  have hG : (fun t => star (Q t)*(f t-Complex.I*g t))=G :=
    funext (fun t => congrArg Prod.snd (hp t))
  have hdF := (hQ.hasDerivAt.mul (hf.hasDerivAt.add (hg.hasDerivAt.const_mul Complex.I))).deriv
  have hdG := (hQ.hasDerivAt.star.mul
    (hf.hasDerivAt.sub (hg.hasDerivAt.const_mul Complex.I))).deriv
  change deriv (fun t => Q t*(f t+Complex.I*g t)) r=
    deriv Q r*(f r+Complex.I*g r)+Q r*(deriv f r+Complex.I*deriv g r) at hdF
  change deriv (fun t => star (Q t)*(f t-Complex.I*g t)) r=
    star (deriv Q r)*(f r-Complex.I*g r)+star (Q r)*(deriv f r-Complex.I*deriv g r) at hdG
  rw [hF] at hdF
  rw [hG] at hdG
  constructor
  · rw [spectralGaugeColumns_apply]
    exact hp r
  · rw [spectralGaugeColumns_apply,spectralGaugeColumns_apply]
    apply Prod.ext
    · exact add_comm _ _ |>.trans hdF.symm
    · exact add_comm _ _ |>.trans hdG.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleShellEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Liouville Cauchy data on a fixed shell are bounded by the physical
radial H¹ density, with a constant independent of the spectral parameters. -/

namespace DefocusingNLS

theorem spectralLiouvilleFactor_norm_sq (h r : ℝ) (hr : 0 < r) :
    ‖homogeneousSpectralLocalizationFactor h r‖^2 = r^11 := by
  rw [homogeneousSpectralLocalizationFactor_norm h r hr,← Real.rpow_mul_natCast hr.le]
  norm_num

theorem spectralLiouvilleSlope_shell_bound (h R B r : ℝ)
    (hh : |h| ≤ 1) (hR : 0 < R) (hRr : R ≤ r) (hrB : r ≤ B) :
    ‖homogeneousSpectralLocalizationSlope h r‖ ≤ 11/(2*R)+B/4 := by
  have hr : 0 < r := hR.trans_le hRr
  have he := norm_add_le (11/(2*(r : ℂ))) ((h : ℂ)*Complex.I*(r : ℂ)/4)
  change ‖homogeneousSpectralLocalizationSlope h r‖ ≤ _ at he
  have hn : ‖(11/(2*(r : ℂ)) : ℂ)‖ = 11/(2*r) := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    norm_num
  have hn' : ‖((h : ℂ)*Complex.I*(r : ℂ)/4 : ℂ)‖ = |h| *r/4 := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    norm_num
  rw [hn,hn'] at he
  apply he.trans
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_mul_of_nonneg_right hh hr.le).trans (by simpa only [one_mul] using hrB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialGaugeEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-ball physical normalization controls the full weighted gauge energy,
including the angular term and the regular origin. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialEnergyDensity_eq (eta : ℝ) (f g : ℝ → ℂ) (r : ℝ) :
    spectralRadialEnergyDensity eta f g r = spectralPhysicalShellDensity f g r+
      eta*r^9*(‖f r‖^2+‖g r‖^2) := by
  dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy,spectralPhysicalShellDensity]
  ring

theorem spectralRadialEnergyDensity_continuous (eta : ℝ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (spectralRadialEnergyDensity eta f g) := by
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  change Continuous (fun r : ℝ => r^11*((‖f r‖^2+‖g r‖^2)+
    (‖deriv f r‖^2+‖deriv g r‖^2))+eta*r^9*(‖f r‖^2+‖g r‖^2))
  fun_prop

theorem spectralRadialGaugeEnergy_pointwise (eta c D r : ℝ) (hc : 0 < c)
    (heta : 0 ≤ eta) (hr : 0 ≤ r) (Q f g F G : ℝ → ℂ)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : c ≤ ‖Q r‖^2) (hdQ : ‖deriv Q r‖ ≤ D) :
    ‖Q r‖^2*spectralRadialEnergyDensity eta f g r ≤
      (1+D^2/c)*spectralRadialEnergyDensity eta F G r := by
  obtain ⟨hv,hd⟩ := spectralGauge_jet_identity Q f g F G r hQ hf hg hp
  have h := spectralGauge_weighted_energy_le (Q r) (deriv Q r) (f r,g r)
    (deriv f r,deriv g r) c D (r^11) (eta*r^9) hc hm hdQ (by positivity) (by positivity)
  rw [hv,hd] at h
  dsimp only [spectralRadialEnergyDensity]
  nlinarith only [h]

theorem spectralRadialGaugeEnergy_integral (eta c D R : ℝ) (hc : 0 < c)
    (heta : 0 ≤ eta) (hR : 0 ≤ R) (Q f g F G : ℝ → ℂ)
    (hQ : ContDiff ℝ 2 Q) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : ∀ r ∈ Icc 0 R, c ≤ ‖Q r‖^2) (hdQ : ∀ r ∈ Ioc 0 R, ‖deriv Q r‖ ≤ D) :
    (∫ r in (0 : ℝ)..R, ‖Q r‖^2*spectralRadialEnergyDensity eta f g r) ≤
      (1+D^2/c)*(∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta F G r) := by
  have hleft := (hQ.continuous.norm.pow 2).mul (spectralRadialEnergyDensity_continuous eta f g hf hg)
  have hright := (spectralRadialEnergyDensity_continuous eta F G hF hG).const_mul (1+D^2/c)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hR (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _)
  intro r hr
  by_cases hz : r=0
  · simp [hz,spectralRadialEnergyDensity]
  · exact spectralRadialGaugeEnergy_pointwise eta c D r hc heta hr.1 Q f g F G
      (hQ.differentiable (by norm_num)).differentiableAt
      (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt hp (hm r hr)
      (hdQ r ⟨lt_of_le_of_ne hr.1 (Ne.symm hz),hr.2⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralEnergyPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every nonzero regular radial eigenpair has strictly positive physical
H1/angular energy on every ball of positive radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem harmonicRadialEigenpair_energy_pos (a b : ℝ) (m : ℕ) (Q f g : ℝ → ℂ)
    (eta : ℝ) (lam : ℂ) (heta : 0 ≤ eta) (hQ : ContinuousOn Q (Ioi 0))
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair a b m Q (eta : ℂ) lam f g)
    (hn : ∃ r : ℝ, 0 < r ∧ (f r ≠ 0 ∨ g r ≠ 0)) (R : ℝ) (hR : 0 < R) :
    0 < ∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta f g r := by
  apply intervalIntegral.integral_pos hR (spectralRadialEnergyDensity_continuous eta f g hf hg).continuousOn
  · intro r hr
    have hr0 := hr.1.le
    dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
    positivity
  · obtain ⟨r,hr,hne⟩ := harmonicRadialEigenpair_nonzero_on_ball a b m Q f g (eta : ℂ) lam hQ hf hg he hn R hR
    refine ⟨r,⟨hr.1.le,hr.2⟩,?_⟩
    have hv : 0 < ‖f r‖^2+‖g r‖^2 := by
      rcases hne with hne | hne
      · have hp := sq_pos_of_pos (norm_pos_iff.mpr hne)
        nlinarith [sq_nonneg ‖g r‖]
      · have hp := sq_pos_of_pos (norm_pos_iff.mpr hne)
        nlinarith [sq_nonneg ‖f r‖]
    have hp := mul_pos (pow_pos hr.1 11) hv
    have hr0 := hr.1
    have hder : 0 ≤ r^11*(‖deriv f r‖^2+‖deriv g r‖^2) := by positivity
    have hang : 0 ≤ eta*r^9*(‖f r‖^2+‖g r‖^2) := by positivity
    dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
    nlinarith only [hp,hder,hang]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralModeScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant nonzero scaling preserves every classical and outgoing condition
of an actual radial mode and scales its fixed-ball energy quadratically. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialEnergyDensity_scale (eta : ℝ) (f g : ℝ → ℂ) (c : ℂ) (r : ℝ) :
    spectralRadialEnergyDensity eta (fun t => c*f t) (fun t => c*g t) r =
      ‖c‖^2*spectralRadialEnergyDensity eta f g r := by
  dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
  simp only [deriv_const_mul_field,norm_mul,mul_pow]
  ring

theorem spectralRadialEnergyIntegral_scale (eta R : ℝ) (f g : ℝ → ℂ) (c : ℂ) :
    (∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta (fun t => c*f t) (fun t => c*g t) r) =
      ‖c‖^2*(∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta f g r) := by
  simp_rw [spectralRadialEnergyDensity_scale]
  exact intervalIntegral.integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero outgoing radial mode can be normalized on any fixed ball.
No outgoing, regularity, or eigenvalue condition changes under this scaling. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem RadialSpectralMode.normalized {a b : ℝ} {m N : ℕ} {Q : ℝ → ℂ} {eta : ℝ} {lam : ℂ}
    (u : RadialSpectralMode a b m N Q (eta : ℂ) lam) (heta : 0 ≤ eta)
    (hQ : ContinuousOn Q (Ioi 0)) (R : ℝ) (hR : 0 < R) :
    ∃ v : RadialSpectralMode a b m N Q (eta : ℂ) lam,
      (∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta v.first v.second r)=1 := by
  let E := ∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta u.first u.second r
  have hE : 0 < E := harmonicRadialEigenpair_energy_pos a b m Q u.first u.second eta lam
    heta hQ u.first_c2 u.second_c2 u.equation u.nonzero R hR
  let c : ℂ := ((Real.sqrt E)⁻¹ : ℝ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hE).ne')
  refine ⟨u.scale c hc,?_⟩
  change (∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta
    (fun r => c*u.first r) (fun r => c*u.second r) r)=1
  rw [spectralRadialEnergyIntegral_scale]
  change ‖c‖^2*E=1
  dsimp only [c]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg E)),
    inv_pow,Real.sq_sqrt hE.le,inv_mul_cancel₀ hE.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexScalarAction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complexification of the existing radial scalar action and test.
The real and imaginary components retain the checked integration identities. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialComplex_deriv_re (f : ℝ → ℂ) (hf : Differentiable ℝ f) :
    deriv (fun r => (f r).re) = fun r => (deriv f r).re := by
  funext r
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hf r).hasDerivAt).deriv

theorem radialComplex_deriv_im (f : ℝ → ℂ) (hf : Differentiable ℝ f) :
    deriv (fun r => (f r).im) = fun r => (deriv f r).im := by
  funext r
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hf r).hasDerivAt).deriv

theorem radialComplexAngularAction_re (n : ℕ) (z : ProfileMatchingBall) (eta : ℝ)
    (q : ℝ → ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (r : ℝ) :
    (radialComplexAngularAction n z eta q f r).re =
      radialAngularScalarAction n z eta q (fun t => (f t).re) r := by
  have hd := radialComplex_deriv_re f (hf.differentiable (by norm_num))
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd := radialComplex_deriv_re (deriv f) (hfd.differentiable (by norm_num))
  simp only [radialComplexAngularAction,radialAngularScalarAction,radialScalarAction,
    radialMassLaplacian,hd,hdd,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem radialComplexAngularAction_im (n : ℕ) (z : ProfileMatchingBall) (eta : ℝ)
    (q : ℝ → ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (r : ℝ) :
    (radialComplexAngularAction n z eta q f r).im =
      radialAngularScalarAction n z eta q (fun t => (f t).im) r := by
  have hd := radialComplex_deriv_im f (hf.differentiable (by norm_num))
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd := radialComplex_deriv_im (deriv f) (hfd.differentiable (by norm_num))
  simp only [radialComplexAngularAction,radialAngularScalarAction,radialScalarAction,
    radialMassLaplacian,hd,hdd,Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  ring

theorem radialComplexTest_re (n : ℕ) (z : ProfileMatchingBall) (s : ℝ)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (r : ℝ) :
    (radialComplexTest n z s f r).re = radialSpectralTest n z s 0
      (fun t => (f t).re) (fun t => (f t).re) r := by
  simp only [radialComplexTest,radialSpectralTest,radialComplex_deriv_re f hf,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]

theorem radialComplexTest_im (n : ℕ) (z : ProfileMatchingBall) (s : ℝ)
    (f : ℝ → ℂ) (hf : Differentiable ℝ f) (r : ℝ) :
    (radialComplexTest n z s f r).im = radialSpectralTest n z s 0
      (fun t => (f t).im) (fun t => (f t).im) r := by
  simp only [radialComplexTest,radialSpectralTest,radialComplex_deriv_im f hf,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexVirial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact complex scalar virial formula is the sum of the two checked
real formulas, with the physical outer boundary retained. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexAngular_virial_identity (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R s : ℝ) (hR : 0 ≤ R)
    (q dq : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R)) (hdq : ContinuousOn dq (Icc 0 R))
    (hqd : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    (∫ r in (0 : ℝ)..R, (star (radialComplexTest n z s f r)*
      radialComplexAngularAction n z eta q f r).re) =
      s*radialComplexAngularForm n z eta R q f+
        radialComplexAngularVirial n z eta R q dq f+
        radialComplexAngularBoundary n z eta R s q f := by
  have hfre : ContDiff ℝ 2 (fun r => (f r).re) := Complex.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 2 (fun r => (f r).im) := Complex.imCLM.contDiff.comp hf
  have hr := radialAngularScalarForm_spectralTest_boundary n z hX hz eta R s 0 hR q dq
    (fun r => (f r).re) (fun r => (f r).re) hq hdq hqd hfre (hfre.of_le (by norm_num))
  have hi := radialAngularScalarForm_spectralTest_boundary n z hX hz eta R s 0 hR q dq
    (fun r => (f r).im) (fun r => (f r).im) hq hdq hqd hfim (hfim.of_le (by norm_num))
  have he r : (star (radialComplexTest n z s f r)*radialComplexAngularAction n z eta q f r).re =
      radialSpectralTest n z s 0 (fun t => (f t).re) (fun t => (f t).re) r*
        radialAngularScalarAction n z eta q (fun t => (f t).re) r+
      radialSpectralTest n z s 0 (fun t => (f t).im) (fun t => (f t).im) r*
        radialAngularScalarAction n z eta q (fun t => (f t).im) r := by
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
      radialComplexTest_re n z s f (hf.differentiable (by norm_num)) r,
      radialComplexTest_im n z s f (hf.differentiable (by norm_num)) r,
      radialComplexAngularAction_re n z eta q f hf r,radialComplexAngularAction_im n z eta q f hf r]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add]
  · rw [hr,hi]
    dsimp only [radialComplexAngularForm,radialComplexAngularVirial,radialComplexAngularBoundary]
    ring
  · exact ((radialSpectralTest_continuousOn n z hX hz R s 0 _ _ hfre (hfre.of_le (by norm_num))).mul
      (radialAngularScalarAction_continuousOn n z hX hz eta R q _ hq hfre)).intervalIntegrable_of_Icc hR
  · exact ((radialSpectralTest_continuousOn n z hX hz R s 0 _ _ hfim (hfim.of_le (by norm_num))).mul
      (radialAngularScalarAction_continuousOn n z hX hz eta R q _ hq hfim)).intervalIntegrable_of_Icc hR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralComplexWeightedSquare
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real and imaginary quadratic forms sum to the complex norm square. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralComplex_integral_sq (R : ℝ) (w : ℝ → ℝ) (u : ℝ → ℂ)
    (hw : Continuous w) (hu : Continuous u) :
    (∫ r in (0 : ℝ)..R, w r*(u r).re^2)+(∫ r in (0 : ℝ)..R, w r*(u r).im^2) =
      ∫ r in (0 : ℝ)..R, w r*‖u r‖^2 := by
  have hr : IntervalIntegrable (fun r => w r*(u r).re^2) volume 0 R :=
    (hw.mul ((Complex.continuous_re.comp hu).pow 2)).intervalIntegrable 0 R
  have hi : IntervalIntegrable (fun r => w r*(u r).im^2) volume 0 R :=
    (hw.mul ((Complex.continuous_im.comp hu).pow 2)).intervalIntegrable 0 R
  rw [← intervalIntegral.integral_add hr hi]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Complex.sq_norm,Complex.normSq_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The zero-pressure complex form is the nonnegative radial-plus-angular
energy appearing in the normalized spectral contradiction. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexAngularForm_zero_nonneg (n : ℕ) (z : ProfileMatchingBall)
    (eta R : ℝ) (he : 0 ≤ eta) (hR : 0 ≤ R) (f : ℝ → ℂ) :
    0 ≤ radialComplexAngularForm n z eta R (fun _ => 0) f := by
  exact add_nonneg (radialAngularScalarForm_nonneg n z eta R he hR _ _ (by simp))
    (radialAngularScalarForm_nonneg n z eta R he hR _ _ (by simp))

theorem radialComplexAngularForm_zero_eq (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    radialComplexAngularForm n z eta R (fun _ => 0) f =
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖deriv f r‖^2)+
      eta*(∫ r in (0 : ℝ)..R, radialAngularDensity n z r*‖f r‖^2) := by
  have hd := spectralComplex_integral_sq R (radialMassDensity n z) (deriv f)
    (radialMassDensity_continuous n z hX hz) hf.continuous_deriv_one
  have hv := spectralComplex_integral_sq R (radialAngularDensity n z) f
    (radialAngularDensity_continuous n z hX hz) hf.continuous
  unfold radialComplexAngularForm radialAngularScalarForm
  rw [radialScalarForm_diag,radialScalarForm_diag,radialAngularForm_diag,radialAngularForm_diag,
    radialComplex_deriv_re f (hf.differentiable (by norm_num)),
    radialComplex_deriv_im f (hf.differentiable (by norm_num))]
  simp only [mul_zero,zero_mul,intervalIntegral.integral_zero,add_zero]
  linear_combination hd+eta*hv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexBoundaryFormula
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The summed real boundary forms have the usual complex norm expression. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexAngularBoundary_eq (n : ℕ) (z : ProfileMatchingBall)
    (eta R s : ℝ) (q : ℝ → ℝ) (f : ℝ → ℂ) (hf : Differentiable ℝ f) :
    radialComplexAngularBoundary n z eta R s q f =
      (radialMassFlux n z R/2)*(q R*‖f R‖^2-‖deriv f R‖^2)-
      radialMassDensity n z R*s*(star (f R)*deriv f R).re+
      (eta*radialAngularDensity n z R*radialMatchedVelocity n z R/2)*‖f R‖^2 := by
  unfold radialComplexAngularBoundary radialAngularScalarBoundary radialSpectralBoundary radialAngularBoundary
  rw [radialComplex_deriv_re f hf,radialComplex_deriv_im f hf]
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.normSq_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleInverseEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-radius Liouville transformation also controls the physical
Cauchy energy from its transformed value and derivative. -/

namespace DefocusingNLS

private theorem inverse_scalar_energy (S u v : ℂ) (L : ℝ) (_hL : 0 ≤ L) (hS : ‖S‖ ≤ L) :
    ‖u‖^2+‖v‖^2 ≤ (3+2*L^2)*(‖u‖^2+‖v+S*u‖^2) := by
  have htri : ‖v‖ ≤ ‖v+S*u‖+L*‖u‖ := by
    have he : v=(v+S*u)-S*u := by ring
    calc
      ‖v‖ = ‖(v+S*u)-S*u‖ := congrArg norm he
      _ ≤ ‖v+S*u‖+‖S*u‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul]; gcongr
  have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb : ‖v‖^2 ≤ 2*‖v+S*u‖^2+2*L^2*‖u‖^2 := by
    nlinarith [sq_nonneg (‖v+S*u‖-L*‖u‖)]
  nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg ‖v+S*u‖),sq_nonneg ‖u‖,sq_nonneg ‖v+S*u‖]

theorem spectralLiouvilleState_inverse_energy (h r : ℝ) (hh : |h| ≤ 1) (hr : 0 < r)
    (u v : ℂ) :
    r^11*(‖u‖^2+‖v‖^2) ≤ (3+2*(11/(2*r)+r/4)^2)*
      (‖homogeneousSpectralLocalizationFactor h r*u‖^2+
        ‖homogeneousSpectralLocalizationFactor h r*(v+homogeneousSpectralLocalizationSlope h r*u)‖^2) := by
  have hb := inverse_scalar_energy (homogeneousSpectralLocalizationSlope h r) u v
    (11/(2*r)+r/4) (by positivity) (spectralLiouvilleSlope_shell_bound h r r r hh hr le_rfl le_rfl)
  have he := mul_le_mul_of_nonneg_left hb (pow_nonneg hr.le 11)
  simp only [norm_mul,mul_pow,spectralLiouvilleFactor_norm_sq h r hr]
  nlinarith only [he]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleWeightedEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The vanishing scaled Liouville Cauchy data control the frequency-weighted
physical boundary energy, with constants depending only on the fixed radius. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralWeightedCauchyEnergy_nonneg (omega : ℝ) (ho : 0 ≤ omega)
    (f g : ℝ → ℂ) (r : ℝ) : 0 ≤ spectralWeightedCauchyEnergy omega f g r := by
  unfold spectralWeightedCauchyEnergy
  positivity

theorem spectralLiouvilleState_inverse_weighted_energy (h r omega : ℝ)
    (hh : |h| ≤ 1) (hr : 0 < r) (ho : 1 ≤ omega) (u v : ℂ) :
    r^11*(omega*‖u‖^2+‖v‖^2) ≤ (3+2*(11/(2*r)+r/4)^2)*
      (omega*‖homogeneousSpectralLocalizationFactor h r*u‖^2+
        ‖homogeneousSpectralLocalizationFactor h r*(v+homogeneousSpectralLocalizationSlope h r*u)‖^2) := by
  have hb := spectralLiouvilleState_inverse_energy h r hh hr u v
  have hv : ‖homogeneousSpectralLocalizationFactor h r*u‖^2 = r^11*‖u‖^2 := by
    rw [norm_mul,mul_pow,spectralLiouvilleFactor_norm_sq h r hr]
  let K := 3+2*(11/(2*r)+r/4)^2
  have hK : 1 ≤ K := by dsimp only [K] <;> nlinarith [sq_nonneg (11/(2*r)+r/4)]
  have ht : 0 ≤ (K-1)*((omega-1)*‖homogeneousSpectralLocalizationFactor h r*u‖^2) :=
    mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg (sub_nonneg.mpr ho) (sq_nonneg _))
  change _ ≤ K*_
  change _ ≤ K*_ at hb
  calc
    r^11*(omega*‖u‖^2+‖v‖^2) = r^11*(‖u‖^2+‖v‖^2)+
        (omega-1)*‖homogeneousSpectralLocalizationFactor h r*u‖^2 := by rw [hv]; ring
    _ ≤ K*(‖homogeneousSpectralLocalizationFactor h r*u‖^2+
        ‖homogeneousSpectralLocalizationFactor h r*(v+homogeneousSpectralLocalizationSlope h r*u)‖^2)+
        (omega-1)*‖homogeneousSpectralLocalizationFactor h r*u‖^2 := add_le_add hb le_rfl
    _ ≤ _ := by nlinarith only [ht]

theorem spectralPhysicalLiouvillePair_inverse_weighted_energy (r omega : ℝ)
    (hr : 0 < r) (ho : 1 ≤ omega) (f g : ℝ → ℂ) :
    r^11*spectralWeightedCauchyEnergy omega f g r ≤ (3+2*(11/(2*r)+r/4)^2)*
      (omega*‖(spectralPhysicalLiouvillePair f g r).1.1‖^2+
        ‖(spectralPhysicalLiouvillePair f g r).1.2‖^2+
        omega*‖(spectralPhysicalLiouvillePair f g r).2.1‖^2+
        ‖(spectralPhysicalLiouvillePair f g r).2.2‖^2) := by
  have hp := spectralLiouvilleState_inverse_weighted_energy 1 r omega (by norm_num) hr ho (f r) (deriv f r)
  have hm := spectralLiouvilleState_inverse_weighted_energy (-1) r omega (by norm_num) hr ho (g r) (deriv g r)
  dsimp only [spectralWeightedCauchyEnergy,spectralPhysicalLiouvillePair,homogeneousSpectralLocalizationState]
  nlinarith only [hp,hm]

theorem spectralPhysicalLiouvillePair_weighted_energy_limit (R : ℝ) (hR : 0 < R)
    (omega : ℕ → ℝ) (hw : Tendsto omega atTop atTop) (f g : ℕ → ℝ → ℂ)
    (hp : Tendsto (fun n => (Real.sqrt (omega n) : ℂ)*
      (spectralPhysicalLiouvillePair (f n) (g n) R).1.1) atTop (𝓝 0))
    (hm : Tendsto (fun n => (Real.sqrt (omega n) : ℂ)*
      (spectralPhysicalLiouvillePair (f n) (g n) R).2.1) atTop (𝓝 0))
    (hdp : Tendsto (fun n => (spectralPhysicalLiouvillePair (f n) (g n) R).1.2) atTop (𝓝 0))
    (hdm : Tendsto (fun n => (spectralPhysicalLiouvillePair (f n) (g n) R).2.2) atTop (𝓝 0)) :
    Tendsto (fun n => R^11*spectralWeightedCauchyEnergy (omega n) (f n) (g n) R) atTop (𝓝 0) := by
  have hsq {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) :
      Tendsto (fun n => ‖a n‖^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using ha.norm.pow 2
  have ht := (((hsq hp).add (hsq hdp)).add (hsq hm)).add (hsq hdm)
  have ht' := ht.const_mul (3+2*(11/(2*R)+R/4)^2)
  simp only [add_zero,mul_zero] at ht'
  apply squeeze_zero' _ _ ht'
  · filter_upwards [hw.eventually (eventually_ge_atTop 1)] with n hn
    exact mul_nonneg (pow_nonneg hR.le 11)
      (spectralWeightedCauchyEnergy_nonneg _ (by linarith) _ _ _)
  · filter_upwards [hw.eventually (eventually_ge_atTop 1)] with n hn
    have hb := spectralPhysicalLiouvillePair_inverse_weighted_energy R (omega n) hR hn (f n) (g n)
    simpa only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (show 0 ≤ omega n by linarith)] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDilationBoundaryEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed-radius dilation boundary form is bounded by its weighted
Cauchy energy whenever its real coefficients obey uniform bounds. -/

namespace DefocusingNLS

theorem spectralDilationBoundary_estimate (M V J omega W Q S A s q : ℝ) (f df : ℂ)
    (hM : 0 ≤ M) (ho : 1 ≤ omega) (hW : 0 ≤ W) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hV : |V| ≤ W*M) (hJ : |J| ≤ W*A*omega*M) (hs : |s| ≤ S) (hq : |q| ≤ Q) :
    |V/2*(q*‖f‖^2-‖df‖^2)-M*s*(star f*df).re+J/2*‖f‖^2| ≤
      (W*(Q+1)+S+W*A)*M*(omega*‖f‖^2+‖df‖^2) := by
  let E := omega*‖f‖^2+‖df‖^2
  have hE : 0 ≤ E := by dsimp only [E] <;> positivity
  have hv : ‖f‖^2 ≤ E := by dsimp only [E] <;> nlinarith [sq_nonneg ‖f‖,sq_nonneg ‖df‖]
  have hd : ‖df‖^2 ≤ E := by dsimp only [E] <;> nlinarith [mul_nonneg (show 0 ≤ omega by linarith) (sq_nonneg ‖f‖)]
  have hwv : omega*‖f‖^2 ≤ E := by dsimp only [E] <;> nlinarith [sq_nonneg ‖df‖]
  have hc : |(star f*df).re| ≤ E := by
    have hr := Complex.abs_re_le_norm (star f*df)
    rw [norm_mul,norm_star] at hr
    have hp : ‖f‖*‖df‖ ≤ E := by nlinarith [sq_nonneg (‖f‖-‖df‖)]
    exact hr.trans hp
  have hqf : |q*‖f‖^2-‖df‖^2| ≤ (Q+1)*E := by
    calc
      _ ≤ |q*‖f‖^2|+|‖df‖^2| := abs_sub _ _
      _ = |q| *‖f‖^2+‖df‖^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖f‖),abs_of_nonneg (sq_nonneg ‖df‖)]
      _ ≤ Q*E+E := add_le_add (mul_le_mul hq hv (sq_nonneg _) hQ) hd
      _ = _ := by ring
  have h1 : |V/2*(q*‖f‖^2-‖df‖^2)| ≤ W*M/2*((Q+1)*E) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact mul_le_mul (div_le_div_of_nonneg_right hV (by norm_num)) hqf (abs_nonneg _) (by positivity)
  have h2 : |M*s*(star f*df).re| ≤ M*S*E := by
    simp only [abs_mul,abs_of_nonneg hM]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs hM) hc (abs_nonneg _) (mul_nonneg hM hS)
  have h3 : |J/2*‖f‖^2| ≤ W*A*M/2*E := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2),abs_of_nonneg (sq_nonneg ‖f‖)]
    calc
      _ ≤ W*A*omega*M/2*‖f‖^2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hJ (by norm_num)) (sq_nonneg _)
      _ = W*A*M/2*(omega*‖f‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwv (by positivity)
  have ht := (abs_add_le (V/2*(q*‖f‖^2-‖df‖^2)-M*s*(star f*df).re) (J/2*‖f‖^2)).trans
    (add_le_add (abs_sub _ _) le_rfl)
  have hpos : 0 ≤ W*M*(Q+1)*E+W*A*M*E := by positivity
  change _ ≤ (W*(Q+1)+S+W*A)*M*E
  nlinarith only [ht,h1,h2,h3,hpos]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationBoundaryBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact angular boundary term is controlled by the frequency-weighted
Cauchy energy, including angular degrees of order square root frequency. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexAngularBoundary_bound (n : ℕ) (z : ProfileMatchingBall)
    (R omega eta W Q S A s : ℝ) (q : ℝ → ℝ) (f : ℝ → ℂ)
    (hR : 0 < R) (ho : 1 ≤ omega) (heta : 0 ≤ eta) (hW : 0 ≤ W)
    (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hang : eta ≤ A*omega) (hw : |radialMatchedVelocity n z R| ≤ W)
    (hs : |s| ≤ S) (hq : |q R| ≤ Q) (hf : Differentiable ℝ f) :
    |radialComplexAngularBoundary n z eta R s q f| ≤
      (W*(Q+1)+S+W*(A/R^2))*radialMassDensity n z R*
        (omega*‖f R‖^2+‖deriv f R‖^2) := by
  have hM : 0 ≤ radialMassDensity n z R := by dsimp only [radialMassDensity] <;> positivity
  have hV : |radialMassFlux n z R| ≤ W*radialMassDensity n z R := by
    change |radialMassDensity n z R*radialMatchedVelocity n z R| ≤ _
    rw [abs_mul,abs_of_nonneg hM]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hw hM
  have hK : radialAngularDensity n z R=radialMassDensity n z R/R^2 := by
    dsimp only [radialAngularDensity,radialMassDensity]
    field_simp
  have hJ : |eta*radialAngularDensity n z R*radialMatchedVelocity n z R| ≤
      W*(A/R^2)*omega*radialMassDensity n z R := by
    rw [hK,abs_mul,abs_mul,abs_of_nonneg heta,abs_of_nonneg (by positivity : 0 ≤ radialMassDensity n z R/R^2)]
    calc
      _ ≤ (A*omega)*(radialMassDensity n z R/R^2)*W :=
        mul_le_mul (mul_le_mul_of_nonneg_right hang (by positivity)) hw (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [radialComplexAngularBoundary_eq n z eta R s q f hf]
  exact spectralDilationBoundary_estimate _ _ _ omega W Q S (A/R^2) s (q R)
    (f R) (deriv f R) hM ho hW hQ hS (by positivity) hV hJ hs hq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformTransportBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual transport-to-mass ratio is bounded uniformly on every fixed ball. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_uniform_transport_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R,
      0 < radialMatchedMassFunction (s i) (z i) r ∧
      |radialMatchedTransportFunction (s i) (z i) r| ≤
        K*radialMatchedMassFunction (s i) (z i) r := by
  obtain ⟨c,M,hc,hM,_,hbound⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  let K := 6*R*M/c
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with i hi
  intro r hr
  let mu := radialMatchedMassFunction (s i) (z i)
  have hmu := radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i)
  have hmur : c ≤ mu r := (hi r hr).1
  have hmuM : ∀ t ∈ Icc 0 r, mu t ≤ M := by
    intro t ht
    exact (le_abs_self (mu t)).trans (by simpa only [mu,radialMatchedMassFunction,Real.norm_eq_abs] using (hi t ⟨ht.1,ht.2.trans hr.2⟩).2)
  have havg := radialAverage_mono mu (fun _ => M) hmu continuous_const r hr.1 hmuM
  rw [radialAverage_const] at havg
  have havg0 : 0 ≤ radialAverage mu r := radialAverage_nonneg mu r (by
    intro t ht
    exact sq_nonneg _)
  have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
  have hcs : 0 ≤ 6-2*radialShootingA (s i) := by linarith [ha.2]
  have hcs6 : 6-2*radialShootingA (s i) ≤ 6 := by linarith [ha.1]
  have hA0 : 0 ≤ radialMatchedTransportFunction (s i) (z i) r := by
    change 0 ≤ (6-2*radialShootingA (s i))*(r*radialAverage mu r)
    exact mul_nonneg hcs (mul_nonneg hr.1 havg0)
  refine ⟨hc.trans_le hmur,?_⟩
  rw [abs_of_nonneg hA0]
  change (6-2*radialShootingA (s i))*(r*radialAverage mu r) ≤ K*mu r
  calc
    _ ≤ 6*(R*M) := by
      apply mul_le_mul hcs6 _ (mul_nonneg hr.1 havg0) (by norm_num)
      exact mul_le_mul hr.2 (by linarith : radialAverage mu r ≤ M) havg0 hR
    _ = K*c := by dsimp only [K]; field_simp
    _ ≤ K*mu r := mul_le_mul_of_nonneg_left hmur hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformVelocityBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The uniformly bounded transport-to-mass ratio is precisely the radial
velocity in the divergence-form spectral identity. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_mass_transport_eq (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialMassFlux n z r=r^11*radialMatchedTransportFunction n z r := by
  rw [radialMassFlux_eq n z hX hz r hr]
  congr 1
  exact radialMatchedWeightedFlux_average_nonneg n z hX hz r hr

theorem radialMatched_uniform_velocity_bound (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R,
      |radialMatchedVelocity (s i) (z i) r| ≤ C ∧
      |radialMassFlux (s i) (z i) r| ≤ C*radialMassDensity (s i) (z i) r := by
  obtain ⟨C,hC,hb⟩ := radialMatched_uniform_transport_bound s hs z z₀ hz hX hm R hR
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with i hi r hr
  have hflux : |radialMassFlux (s i) (z i) r| ≤ C*radialMassDensity (s i) (z i) r := by
    rw [radialMatched_mass_transport_eq (s i) (z i) (hX i) (hm i) r hr.1,
      abs_mul,abs_of_nonneg (pow_nonneg hr.1 11)]
    have hh := mul_le_mul_of_nonneg_left (hi r hr).2 (pow_nonneg hr.1 11)
    simpa only [radialMassDensity,radialMatchedMassFunction,mul_assoc,mul_left_comm] using hh
  refine ⟨?_,hflux⟩
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    simpa [radialMatchedVelocity,radialVelocity] using hC
  · have hmass : 0 < radialMassDensity (s i) (z i) r :=
      mul_pos (pow_pos hp 11) (hi r hr).1
    change |radialMassDensity (s i) (z i) r*radialMatchedVelocity (s i) (z i) r| ≤ _ at hflux
    rw [abs_mul,abs_of_pos hmass] at hflux
    exact (mul_le_mul_iff_right₀ hmass).mp (by simpa only [mul_comm] using hflux)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationBoundaryLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual exterior pressure and velocity bounds make the two dilation
boundary forms vanish with the weighted gauge Cauchy energy. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_dilation_boundary_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R A : ℝ) (hR : innerBoundaryRadius < R) (hA : 0 ≤ A)
    (omega eta : ℕ → ℝ) (hw : Tendsto omega atTop atTop) (he : ∀ i, 0 ≤ eta i)
    (hang : ∀ᶠ i in atTop, eta i ≤ A*omega i)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (henergy : Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) atTop (𝓝 0)) :
    Tendsto (fun i => radialComplexAngularBoundary (s i) (z i) (eta i) R
      ((6-2*radialShootingA (s i))/2) (radialSpectralPressure (s i) (z i)) (f i)) atTop (𝓝 0) ∧
    Tendsto (fun i => radialComplexAngularBoundary (s i) (z i) (eta i) R
      ((6-2*radialShootingA (s i))/2) (fun _ => 0) (g i)) atTop (𝓝 0) := by
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  obtain ⟨W,hW,hvel⟩ := radialMatched_uniform_velocity_bound s hs z z₀ hz hX hm R hR0.le
  let K := W*(1/R^2+1)+3+W*(A/R^2)
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  have ht := henergy.const_mul K
  simp only [mul_zero] at ht
  have hb : ∀ᶠ i in atTop,
      |radialComplexAngularBoundary (s i) (z i) (eta i) R
        ((6-2*radialShootingA (s i))/2) (radialSpectralPressure (s i) (z i)) (f i)| ≤
        K*(radialMassDensity (s i) (z i) R*spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) ∧
      |radialComplexAngularBoundary (s i) (z i) (eta i) R
        ((6-2*radialShootingA (s i))/2) (fun _ => 0) (g i)| ≤
        K*(radialMassDensity (s i) (z i) R*spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) := by
    filter_upwards [hvel,hang,hw.eventually (eventually_ge_atTop 1),
      hs.tendsto_atTop.eventually (radialMatched_exterior_pressure_small 1 (by norm_num))] with i hvi hai hoi hqi
    have has := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    have hshift : |(6-2*radialShootingA (s i))/2| ≤ 3 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hq : |radialSpectralPressure (s i) (z i) R| ≤ 1/R^2 := by
      have hq0 : 0 ≤ radialSpectralPressure (s i) (z i) R := by
        dsimp only [radialSpectralPressure]
        exact div_nonneg (by positivity) has.1.le
      rw [abs_of_nonneg hq0]
      apply (le_div_iff₀ (sq_pos_of_pos hR0)).mpr
      have hh := hqi (z i) R hR
      change R^2*radialSpectralPressure (s i) (z i) R < 1 at hh
      linarith only [hh]
    have hM : 0 ≤ radialMassDensity (s i) (z i) R := by dsimp only [radialMassDensity] <;> positivity
    have hEf : omega i*‖f i R‖^2+‖deriv (f i) R‖^2 ≤ spectralWeightedCauchyEnergy (omega i) (f i) (g i) R := by
      dsimp only [spectralWeightedCauchyEnergy]
      nlinarith [mul_nonneg (show 0 ≤ omega i by linarith) (sq_nonneg ‖g i R‖),sq_nonneg ‖deriv (g i) R‖]
    have hEg : omega i*‖g i R‖^2+‖deriv (g i) R‖^2 ≤ spectralWeightedCauchyEnergy (omega i) (f i) (g i) R := by
      dsimp only [spectralWeightedCauchyEnergy]
      nlinarith [mul_nonneg (show 0 ≤ omega i by linarith) (sq_nonneg ‖f i R‖),sq_nonneg ‖deriv (f i) R‖]
    have hcoeff := mul_nonneg hK hM
    have hfB := radialComplexAngularBoundary_bound (s i) (z i) R (omega i) (eta i) W (1/R^2) 3 A
      ((6-2*radialShootingA (s i))/2) (radialSpectralPressure (s i) (z i)) (f i)
      hR0 hoi (he i) hW (by positivity) (by norm_num) hA hai (hvi R ⟨hR0.le,le_rfl⟩).1 hshift hq
      ((hf i).differentiable (by norm_num))
    have hgB := radialComplexAngularBoundary_bound (s i) (z i) R (omega i) (eta i) W (1/R^2) 3 A
      ((6-2*radialShootingA (s i))/2) (fun _ => 0) (g i)
      hR0 hoi (he i) hW (by positivity) (by norm_num) hA hai (hvi R ⟨hR0.le,le_rfl⟩).1 hshift (by simp <;> positivity)
      ((hg i).differentiable (by norm_num))
    constructor
    · exact hfB.trans (by simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left hEf hcoeff)
    · exact hgB.trans (by simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left hEg hcoeff)
  constructor
  · exact squeeze_zero_norm' (hb.mono (fun i hi => by simpa only [Real.norm_eq_abs] using hi.1)) ht
  · exact squeeze_zero_norm' (hb.mono (fun i hi => by simpa only [Real.norm_eq_abs] using hi.2)) ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexGaugeAction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual gauge eigenmodes satisfy the regular complex scalar equations,
with the exact mass density and transport field used by the virial form. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_complex_flux_eq (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (f g : ℝ → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    spectralGaugeFirstFlux (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g r =
      (radialMassDensity n z r : ℂ)*deriv f r-(radialMassFlux n z r : ℂ)*g r ∧
    spectralGaugeSecondFlux (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g r =
      (radialMassDensity n z r : ℂ)*deriv g r+(radialMassFlux n z r : ℂ)*f r := by
  have hm : r^11*radialMatchedTransportFunction n z r=radialMassFlux n z r := by
    rw [radialMassFlux_eq n z hX hz r hr]
    congr 1
    exact (radialMatchedWeightedFlux_average_nonneg n z hX hz r hr).symm
  have hmc := congrArg (fun x : ℝ => (x : ℂ)) hm
  push_cast at hmc
  constructor
  · dsimp only [spectralGaugeFirstFlux,radialMassDensity,radialMatchedMassFunction]
    push_cast
    rw [← hmc]
    ring
  · dsimp only [spectralGaugeSecondFlux,radialMassDensity,radialMatchedMassFunction]
    push_cast
    rw [← hmc]
    ring

theorem radialMatched_complex_action (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta : ℝ) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) (eta : ℂ) lam f g) (r : ℝ) (hr : 0 < r) :
    radialComplexAngularAction n z eta (radialSpectralPressure n z) f r =
      -(radialMassDensity n z r : ℂ)*(lam*g r+(radialMatchedVelocity n z r : ℂ)*deriv g r) ∧
    radialComplexAngularAction n z eta (fun _ => 0) g r =
      (radialMassDensity n z r : ℂ)*(lam*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r) := by
  have hm := (radialMassDensity_hasDerivAt n z hX hz r).ofReal_comp
  have hw := (radialMassFlux_hasDerivAt n z hX hz r hr).ofReal_comp
  have hdf : DifferentiableAt ℝ (deriv f) r := (hf.deriv' (n := 1)).differentiable (by norm_num) r
  have hdg : DifferentiableAt ℝ (deriv g) r := (hg.deriv' (n := 1)).differentiable (by norm_num) r
  have hF := (hm.mul hdf.hasDerivAt).sub (hw.mul (hg.differentiable (by norm_num) r).hasDerivAt)
  have hG := (hm.mul hdg.hasDerivAt).add (hw.mul (hf.differentiable (by norm_num) r).hasDerivAt)
  have heqF : spectralGaugeFirstFlux (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g
      =ᶠ[𝓝 r] (fun t => (radialMassDensity n z t : ℂ)*deriv f t-(radialMassFlux n z t : ℂ)*g t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (radialMatched_complex_flux_eq n z hX hz f g t ht.le).1
  have heqG : spectralGaugeSecondFlux (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g
      =ᶠ[𝓝 r] (fun t => (radialMassDensity n z t : ℂ)*deriv g t+(radialMassFlux n z t : ℂ)*f t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (radialMatched_complex_flux_eq n z hX hz f g t ht.le).2
  obtain ⟨hFs,hGs⟩ := radialMatchedGauge_flux n z hX hz (eta : ℂ) lam f g hf hg he r hr
  have hfirst := (hF.congr_of_eventuallyEq heqF).unique hFs
  have hsecond := (hG.congr_of_eventuallyEq heqG).unique hGs
  have hp : radialSpectralPressure n z r=
      2*((n+radialInnerShootingThreshold : ℕ) : ℝ)*‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) := by
    dsimp only [radialSpectralPressure,radialShootingA]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  constructor
  · dsimp only [radialComplexAngularAction]
    rw [hp]
    dsimp only [radialMatchedGaugeFirstSource,radialMassDensity,radialMassFlux,
      radialMatchedMassFunction,radialAngularDensity] at hfirst ⊢
    dsimp only [radialMatchedVelocity] at *
    push_cast at hfirst ⊢
    linear_combination -hfirst
  · dsimp only [radialComplexAngularAction]
    dsimp only [radialMatchedGaugeSecondSource,radialMassDensity,radialMassFlux,
      radialMatchedMassFunction,radialAngularDensity] at hsecond ⊢
    dsimp only [radialMatchedVelocity] at *
    push_cast at hsecond ⊢
    linear_combination -hsecond

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDilationPairing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The skew cancellation for the dilation test uses its real constant shift.
This is the pointwise algebra behind the complex virial identity. -/

namespace DefocusingNLS

theorem spectralDilationCross_skew (w s : ℝ) (lam f g df dg : ℂ) :
    (star ((s : ℂ)*f+(w : ℂ)*df)*(-lam*g-(w : ℂ)*dg)+
      star ((s : ℂ)*g+(w : ℂ)*dg)*(lam*f+(w : ℂ)*df)).re =
      ((lam-(s : ℂ))*spectralDilationCross w s f g df dg).re := by
  simp only [spectralDilationCross,Complex.star_def,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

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

theorem radialMatched_complex_dilation_identity (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R s : ℝ) (hR : 0 ≤ R) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) (eta : ℂ) lam f g) :
    (s*radialComplexAngularForm n z eta R (radialSpectralPressure n z) f+
      radialComplexAngularVirial n z eta R (radialSpectralPressure n z) (deriv (radialSpectralPressure n z)) f+
      radialComplexAngularBoundary n z eta R s (radialSpectralPressure n z) f)+
    (s*radialComplexAngularForm n z eta R (fun _ => 0) g+
      radialComplexAngularVirial n z eta R (fun _ => 0) (fun _ => 0) g+
      radialComplexAngularBoundary n z eta R s (fun _ => 0) g) =
      ((lam-(s : ℂ))*radialComplexDilationPairing n z R s f g).re := by
  have hq := (radialSpectralPressure_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hdq := radialSpectralPressure_deriv_continuousOn n z hX hz R
  have hF := radialComplexAngular_virial_identity n z hX hz eta R s hR _ _ hq hdq
    (fun r _ => radialSpectralPressure_hasDerivAt n z hX hz r) f hf
  have hG := radialComplexAngular_virial_identity n z hX hz eta R s hR
    (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const
    (fun r _ => hasDerivAt_const r 0) g hg
  let I := fun r : ℝ => (radialMassDensity n z r : ℂ)*
    spectralDilationCross (radialMatchedVelocity n z r) s (f r) (g r) (deriv f r) (deriv g r)
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  have hddf := (hf.deriv' (n := 1)).continuous_deriv (by norm_num)
  have hddg := (hg.deriv' (n := 1)).continuous_deriv (by norm_num)
  have hm := (radialMassDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hms := radialMassSlope_continuousOn n z hX hz R
  have hw := radialMatchedVelocity_continuousOn n z hX hz R
  have ha := (radialAngularDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hIc : ContinuousOn I (Icc 0 R) := by dsimp only [I,spectralDilationCross]; fun_prop
  have hAF : ContinuousOn (radialComplexAngularAction n z eta (radialSpectralPressure n z) f) (Icc 0 R) := by
    change ContinuousOn (fun r => -(radialMassDensity n z r : ℂ)*deriv (deriv f) r-
      (radialMassSlope n z r : ℂ)*deriv f r+
      (radialMassDensity n z r*radialSpectralPressure n z r+eta*radialAngularDensity n z r : ℝ)*f r) (Icc 0 R)
    fun_prop
  have hAG : ContinuousOn (radialComplexAngularAction n z eta (fun _ => 0) g) (Icc 0 R) := by
    change ContinuousOn (fun r => -(radialMassDensity n z r : ℂ)*deriv (deriv g) r-
      (radialMassSlope n z r : ℂ)*deriv g r+
      (radialMassDensity n z r*0+eta*radialAngularDensity n z r : ℝ)*g r) (Icc 0 R)
    fun_prop
  have hTF : ContinuousOn (radialComplexTest n z s f) (Icc 0 R) := by
    change ContinuousOn (fun r => (s : ℂ)*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r) (Icc 0 R)
    fun_prop
  have hTG : ContinuousOn (radialComplexTest n z s g) (Icc 0 R) := by
    change ContinuousOn (fun r => (s : ℂ)*g r+(radialMatchedVelocity n z r : ℂ)*deriv g r) (Icc 0 R)
    fun_prop
  have hFI : IntervalIntegrable (fun r => (star (radialComplexTest n z s f r)*
      radialComplexAngularAction n z eta (radialSpectralPressure n z) f r).re) volume 0 R :=
    (Complex.continuous_re.comp_continuousOn (hTF.star.mul hAF)).intervalIntegrable_of_Icc hR
  have hGI : IntervalIntegrable (fun r => (star (radialComplexTest n z s g r)*
      radialComplexAngularAction n z eta (fun _ => 0) g r).re) volume 0 R :=
    (Complex.continuous_re.comp_continuousOn (hTG.star.mul hAG)).intervalIntegrable_of_Icc hR
  rw [← hF,← hG,← intervalIntegral.integral_add hFI hGI]
  have hpoint r (hr : r ∈ Icc 0 R) :
      (star (radialComplexTest n z s f r)*radialComplexAngularAction n z eta (radialSpectralPressure n z) f r).re+
      (star (radialComplexTest n z s g r)*radialComplexAngularAction n z eta (fun _ => 0) g r).re =
        ((lam-(s : ℂ))*I r).re := by
    by_cases hr0 : r=0
    · simp [hr0,I,radialComplexAngularAction,radialMassDensity,radialMassSlope,radialAngularDensity]
    · obtain ⟨hAf,hAg⟩ := radialMatched_complex_action n z hX hz eta lam f g hf hg he r
        (lt_of_le_of_ne hr.1 (Ne.symm hr0))
      rw [hAf,hAg,← Complex.add_re]
      dsimp only [radialComplexTest,I]
      rw [show star ((s : ℂ)*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r)*
          (-(radialMassDensity n z r : ℂ)*(lam*g r+(radialMatchedVelocity n z r : ℂ)*deriv g r))+
          star ((s : ℂ)*g r+(radialMatchedVelocity n z r : ℂ)*deriv g r)*
          ((radialMassDensity n z r : ℂ)*(lam*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r)) =
        (radialMassDensity n z r : ℂ)*(star ((s : ℂ)*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r)*
          (-lam*g r-(radialMatchedVelocity n z r : ℂ)*deriv g r)+
          star ((s : ℂ)*g r+(radialMatchedVelocity n z r : ℂ)*deriv g r)*
          (lam*f r+(radialMatchedVelocity n z r : ℂ)*deriv f r)) by ring]
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        spectralDilationCross_skew]
      rw [show (lam-(s : ℂ))*((radialMassDensity n z r : ℂ)*
          spectralDilationCross (radialMatchedVelocity n z r) s (f r) (g r) (deriv f r) (deriv g r)) =
        (radialMassDensity n z r : ℂ)*((lam-(s : ℂ))*
          spectralDilationCross (radialMatchedVelocity n z r) s (f r) (g r) (deriv f r) (deriv g r)) by ring]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hIint := hIc.intervalIntegrable_of_Icc (μ := volume) hR
  have hRe : (∫ r in (0 : ℝ)..R, ((lam-(s : ℂ))*I r).re) =
      ((∫ r in (0 : ℝ)..R, (lam-(s : ℂ))*I r)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hIint.const_mul _)
  calc
    _ = ∫ r in (0 : ℝ)..R, ((lam-(s : ℂ))*I r).re := by
      apply intervalIntegral.integral_congr
      intro r hr
      exact hpoint r (by simpa only [uIcc_of_le hR] using hr)
    _ = _ := by rw [hRe,intervalIntegral.integral_const_mul]; rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShiftedVirialCoercivity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The half-divergence shift cancels the pressure energy. Positive radial
and angular deformation control the remaining gradient energy. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialShiftedVirial_coercive (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R k C : ℝ) (heta : 0 ≤ eta) (hR : 0 ≤ R)
    (q dq f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hdq : ContinuousOn dq (Icc 0 R))
    (hvel : ∀ r ∈ Icc 0 R, k ≤ deriv (radialMatchedVelocity n z) r ∧
      k ≤ radialMatchedVelocityRatio n z r)
    (hp : ∀ r ∈ Icc 0 R, radialMatchedVelocity n z r*dq r ≤ C) :
    k*radialAngularScalarForm n z eta R (fun _ => 0) f f ≤
      ((6-2*radialShootingA n)/2)*radialAngularScalarForm n z eta R q f f+
        radialAngularScalarVirial n z eta R q dq f+
        (C/2)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*(f r)^2) := by
  let a := (6-2*radialShootingA n)/2
  have hM := (radialMassDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hD := radialDriftDensity_continuousOn n z hX hz R
  have hF := radialMassFlux_continuousOn n z hX hz R
  have hA := (radialAngularDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hV := radialMatchedVelocityRatio_continuousOn n z hX hz R
  have hdf := hf.continuous_deriv_one.continuousOn (s := Icc 0 R)
  have hfc := hf.continuous.continuousOn (s := Icc 0 R)
  have hgrad : (k-a)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2) ≤
      ∫ r in (0 : ℝ)..R, radialDriftDensity n z r*(deriv f r)^2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR
      (((hM.mul (hdf.pow 2)).const_mul (k-a)).intervalIntegrable_of_Icc hR)
      ((hD.mul (hdf.pow 2)).intervalIntegrable_of_Icc hR)
    intro r hr
    dsimp only [Pi.mul_apply,Pi.pow_apply]
    rw [radialDriftDensity_eq n z hX hz r hr.1]
    have hm : 0 ≤ radialMassDensity n z r := by
      have hr0 := hr.1
      dsimp only [radialMassDensity]
      positivity
    have hh := mul_le_mul_of_nonneg_right (hvel r hr).1 (mul_nonneg hm (sq_nonneg (deriv f r)))
    dsimp only [a]
    nlinarith only [hh]
  have hpress : (∫ r in (0 : ℝ)..R, radialMassFlux n z r*dq r*(f r)^2) ≤
      C*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*(f r)^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR
      (((hF.mul hdq).mul (hfc.pow 2)).intervalIntegrable_of_Icc hR)
      (((hM.mul (hfc.pow 2)).const_mul C).intervalIntegrable_of_Icc hR)
    intro r hr
    dsimp only [Pi.mul_apply,Pi.pow_apply]
    have hm : 0 ≤ radialMassDensity n z r := by
      have hr0 := hr.1
      dsimp only [radialMassDensity]
      positivity
    have hh := mul_le_mul_of_nonneg_right (hp r hr) (mul_nonneg hm (sq_nonneg (f r)))
    change radialMassDensity n z r*radialMatchedVelocity n z r*dq r*(f r)^2 ≤ _
    nlinarith only [hh]
  have hang : k*radialAngularForm n z R f f ≤
      ∫ r in (0 : ℝ)..R, radialMatchedVelocityRatio n z r*radialAngularDensity n z r*(f r)^2 := by
    rw [radialAngularForm_diag,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR
      (((hA.mul (hfc.pow 2)).const_mul k).intervalIntegrable_of_Icc hR)
      (((hV.mul hA).mul (hfc.pow 2)).intervalIntegrable_of_Icc hR)
    intro r hr
    dsimp only [Pi.mul_apply,Pi.pow_apply]
    have ha : 0 ≤ radialAngularDensity n z r := by
      have hr0 := hr.1
      dsimp only [radialAngularDensity]
      positivity
    have hh := mul_le_mul_of_nonneg_right (hvel r hr).2 (mul_nonneg ha (sq_nonneg (f r)))
    nlinarith only [hh]
  have hang' := mul_le_mul_of_nonneg_left hang heta
  dsimp only [radialAngularScalarForm,radialAngularScalarVirial,radialScalarVirial,radialAngularVirial]
  rw [radialScalarForm_diag,radialScalarForm_diag]
  simp only [mul_zero,zero_mul,intervalIntegral.integral_zero,add_zero]
  dsimp only [a] at hgrad
  nlinarith only [hgrad,hpress,hang']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexVirialCoercivity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual pressure and deformation estimates give uniform complex
virial coercivity, with only the first-component L2 mass as an error. -/

open Set Filter MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexShiftedVirial_coercive (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R k C : ℝ) (heta : 0 ≤ eta) (hR : 0 ≤ R)
    (q dq : ℝ → ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (hdq : ContinuousOn dq (Icc 0 R))
    (hvel : ∀ r ∈ Icc 0 R, k ≤ deriv (radialMatchedVelocity n z) r ∧
      k ≤ radialMatchedVelocityRatio n z r)
    (hp : ∀ r ∈ Icc 0 R, radialMatchedVelocity n z r*dq r ≤ C) :
    k*radialComplexAngularForm n z eta R (fun _ => 0) f ≤
      ((6-2*radialShootingA n)/2)*radialComplexAngularForm n z eta R q f+
        radialComplexAngularVirial n z eta R q dq f+
        (C/2)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖f r‖^2) := by
  have hfr : ContDiff ℝ 1 (fun r => (f r).re) := Complex.reCLM.contDiff.comp hf
  have hfi : ContDiff ℝ 1 (fun r => (f r).im) := Complex.imCLM.contDiff.comp hf
  have hr := radialShiftedVirial_coercive n z hX hz eta R k C heta hR q dq
    (fun r => (f r).re) hfr hdq hvel hp
  have hi := radialShiftedVirial_coercive n z hX hz eta R k C heta hR q dq
    (fun r => (f r).im) hfi hdq hvel hp
  have hM := radialMassDensity_continuous n z hX hz
  have hsum : (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(f r).re^2)+
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(f r).im^2) =
      ∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖f r‖^2 := by
    have hri : IntervalIntegrable (fun r => radialMassDensity n z r*(f r).re^2) volume 0 R :=
      (hM.mul (hfr.continuous.pow 2)).intervalIntegrable 0 R
    have hii : IntervalIntegrable (fun r => radialMassDensity n z r*(f r).im^2) volume 0 R :=
      (hM.mul (hfi.continuous.pow 2)).intervalIntegrable 0 R
    rw [← intervalIntegral.integral_add hri hii]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [Complex.sq_norm,Complex.normSq_apply]
    ring
  have heq := congrArg (fun x : ℝ => (C/2)*x) hsum
  dsimp only [radialComplexAngularForm,radialComplexAngularVirial]
  nlinarith only [hr,hi,heq]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationBulkBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex virial identity controls both gradient energies by
its cross pairing, explicit boundary terms and the first-component mass. -/

open Set Filter MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_dilation_bulk_bound :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ eta R : ℝ, 0 ≤ eta → 0 ≤ R →
      ∀ (lam : ℂ) (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      IsRadialLogGaugeEigenpair (n+radialInnerShootingThreshold)
        (radialMatchedEvenProfile n z) (eta : ℂ) lam f g →
      k*(radialComplexAngularForm n z eta R (fun _ => 0) f+
        radialComplexAngularForm n z eta R (fun _ => 0) g) ≤
      ((lam-(((6-2*radialShootingA n)/2 : ℝ) : ℂ))*
        radialComplexDilationPairing n z R ((6-2*radialShootingA n)/2) f g).re-
      radialComplexAngularBoundary n z eta R ((6-2*radialShootingA n)/2) (radialSpectralPressure n z) f-
      radialComplexAngularBoundary n z eta R ((6-2*radialShootingA n)/2) (fun _ => 0) g+
      800*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖f r‖^2) := by
  obtain ⟨k,hk,hdef⟩ := radialMatched_uniform_deformation
  refine ⟨k,hk,?_⟩
  filter_upwards [hdef,radialMatched_global_pressure_transport_bound] with n hn hp
  intro z hX hz eta R heta hR lam f g hf hg he
  have hdq := radialSpectralPressure_deriv_continuousOn n z hX hz R
  have hvel r (hr : r ∈ Icc 0 R) : k ≤ deriv (radialMatchedVelocity n z) r ∧
      k ≤ radialMatchedVelocityRatio n z r := hn z hX hz r hr.1
  have hpress r (hr : r ∈ Icc 0 R) :
      radialMatchedVelocity n z r*deriv (radialSpectralPressure n z) r ≤ 1600 := hp z hX hz r hr.1
  have hfp := radialComplexShiftedVirial_coercive n z hX hz eta R k 1600 heta hR
    (radialSpectralPressure n z) (deriv (radialSpectralPressure n z)) f
    (hf.of_le (by norm_num)) hdq hvel hpress
  have hgp := radialComplexShiftedVirial_coercive n z hX hz eta R k 0 heta hR
    (fun _ => 0) (fun _ => 0) g (hg.of_le (by norm_num)) continuousOn_const hvel (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  norm_num only [show (1600 : ℝ)/2=800 by norm_num,zero_div,zero_mul,add_zero] at hfp hgp
  have hid := radialMatched_complex_dilation_identity n z hX hz eta R
    ((6-2*radialShootingA n)/2) hR lam f g hf hg he
  linarith only [hfp,hgp,hid]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationCrossBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing weighted boundary energy controls both the ordinary cross
boundary term and the cross term multiplied by the spectral frequency. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralCrossBoundary_bound (M V W omega : ℝ) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (ho : 1 ≤ omega) (hV : |V| ≤ W*M) (f g df dg : ℂ) :
    ‖(V : ℂ)*star f*g‖ ≤ W*M*(omega*(‖f‖^2+‖g‖^2)+‖df‖^2+‖dg‖^2) ∧
    ‖(omega : ℂ)*((V : ℂ)*star f*g)‖ ≤
      W*M*(omega*(‖f‖^2+‖g‖^2)+‖df‖^2+‖dg‖^2) := by
  have ho0 : 0 ≤ omega := by linarith
  have hp : ‖f‖*‖g‖ ≤ ‖f‖^2+‖g‖^2 := by nlinarith [sq_nonneg (‖f‖-‖g‖)]
  have ht := mul_le_mul_of_nonneg_left hp ho0
  have he := mul_le_mul_of_nonneg_right ho (add_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖g‖))
  have hd : 0 ≤ ‖df‖^2+‖dg‖^2 := by positivity
  have hb : ‖(V : ℂ)*star f*g‖ ≤ W*M*(‖f‖*‖g‖) := by
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hV (mul_nonneg (norm_nonneg f) (norm_nonneg g))
  constructor
  · exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hW hM))
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho0]
    calc
      _ ≤ omega*(W*M*(‖f‖*‖g‖)) := mul_le_mul_of_nonneg_left hb ho0
      _ = W*M*(omega*(‖f‖*‖g‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hW hM)

theorem radialMatched_dilation_cross_boundary_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R : ℝ) (hR : 0 ≤ R) (omega : ℕ → ℝ) (hw : Tendsto omega atTop atTop)
    (f g : ℕ → ℝ → ℂ)
    (henergy : Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) atTop (𝓝 0)) :
    Tendsto (fun i => (radialMassFlux (s i) (z i) R : ℂ)*star (f i R)*g i R) atTop (𝓝 0) ∧
    Tendsto (fun i => (omega i : ℂ)*((radialMassFlux (s i) (z i) R : ℂ)*star (f i R)*g i R)) atTop (𝓝 0) := by
  obtain ⟨W,hW,hvel⟩ := radialMatched_uniform_velocity_bound s hs z z₀ hz hX hm R hR
  have ht := henergy.const_mul W
  simp only [mul_zero] at ht
  have hb : ∀ᶠ i in atTop,
      ‖(radialMassFlux (s i) (z i) R : ℂ)*star (f i R)*g i R‖ ≤ W*(radialMassDensity (s i) (z i) R*
        spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) ∧
      ‖(omega i : ℂ)*((radialMassFlux (s i) (z i) R : ℂ)*star (f i R)*g i R)‖ ≤
        W*(radialMassDensity (s i) (z i) R*spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) := by
    filter_upwards [hvel,hw.eventually (eventually_ge_atTop 1)] with i hi hoi
    have hh := spectralCrossBoundary_bound (radialMassDensity (s i) (z i) R)
      (radialMassFlux (s i) (z i) R) W (omega i) (by dsimp only [radialMassDensity] <;> positivity)
      hW hoi (hi R ⟨hR,le_rfl⟩).2 (f i R) (g i R) (deriv (f i) R) (deriv (g i) R)
    simpa only [spectralWeightedCauchyEnergy,mul_assoc] using hh
  exact ⟨squeeze_zero_norm' (hb.mono (fun _ h => h.1)) ht,
    squeeze_zero_norm' (hb.mono (fun _ h => h.2)) ht⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalContinuousTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A classical flux can be tested against its own C¹ eigenfunction;
compact support is unnecessary on the finite radial interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralClassicalFlux_continuous_test (R : ℝ) (hR : 0 ≤ R) (F H φ : ℝ → ℂ)
    (hF : ContinuousOn F (Icc 0 R)) (hH : ContinuousOn H (Icc 0 R))
    (hD : ∀ r ∈ Ioo 0 R, HasDerivAt F (H r) r) (h0 : F 0=0)
    (hφ : ContDiff ℝ 1 φ) :
    (∫ r in (0 : ℝ)..R, star (deriv φ r)*F r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*H r)=star (φ R)*F R := by
  have he : (∫ r in (0 : ℝ)..R, star (φ r)*H r)=
      star (φ R)*F R-star (φ 0)*F 0-
        ∫ r in (0 : ℝ)..R, star (deriv φ r)*F r := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le hR] using hφ.continuous.star.continuousOn (s := Icc 0 R)
    · simpa only [uIcc_of_le hR] using hF
    · intro r _
      exact ((hφ.differentiable (by norm_num) r).hasDerivAt).star
    · intro r hr
      exact hD r (by simpa only [min_eq_left hR,max_eq_right hR] using hr)
    · exact (hφ.continuous_deriv (by norm_num)).star.intervalIntegrable 0 R
    · exact hH.intervalIntegrable_of_Icc hR
  rw [h0,mul_zero,sub_zero] at he
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDilationDecomposition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrating the derivative in this decomposition separates the real
volume pairing from the imaginary boundary flux. -/

namespace DefocusingNLS

theorem spectralDilationCross_decomposition (w s : ℝ) (f g df dg : ℂ) :
    spectralDilationCross w s f g df dg+
      ((2*s : ℝ) : ℂ)*star f*g+(w : ℂ)*(star df*g+star f*dg) =
      ((2*(w*(star dg*f).re+s*(star g*f).re) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [spectralDilationCross,Complex.star_def,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationPairingBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dilation cross pairing is a real volume term plus its exact complex
boundary correction. Its imaginary part is entirely a boundary flux. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_dilation_pairing_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    radialComplexDilationPairing n z R ((6-2*radialShootingA n)/2) f g =
      ((2*(∫ r in (0 : ℝ)..R, radialMassFlux n z r*(star (deriv g r)*f r).re+
        ((6-2*radialShootingA n)/2)*radialMassDensity n z r*(star (g r)*f r).re) : ℝ) : ℂ)-
      (radialMassFlux n z R : ℂ)*star (f R)*g R := by
  let c := 6-2*radialShootingA n
  let s := c/2
  let F := fun r : ℝ => (radialMassFlux n z r : ℂ)*star (f r)*g r
  let H := fun r : ℝ => (c*radialMassDensity n z r : ℝ)*star (f r)*g r+
    (radialMassFlux n z r : ℂ)*(star (deriv f r)*g r+star (f r)*deriv g r)
  let V := fun r : ℝ => radialMassFlux n z r*(star (deriv g r)*f r).re+
    s*radialMassDensity n z r*(star (g r)*f r).re
  let I := fun r : ℝ => (radialMassDensity n z r : ℂ)*
    spectralDilationCross (radialMatchedVelocity n z r) s (f r) (g r) (deriv f r) (deriv g r)
  have hmc := (radialMassDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hwc := radialMatchedVelocity_continuousOn n z hX hz R
  have hvc := radialMassFlux_continuousOn n z hX hz R
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdf := hf.continuous_deriv_one
  have hdg := hg.continuous_deriv_one
  have hFc : ContinuousOn F (Icc 0 R) := by dsimp only [F]; fun_prop
  have hHc : ContinuousOn H (Icc 0 R) := by dsimp only [H]; fun_prop
  have hVc : ContinuousOn V (Icc 0 R) := by dsimp only [V]; fun_prop
  have hIc : ContinuousOn I (Icc 0 R) := by dsimp only [I,spectralDilationCross]; fun_prop
  have hd r (hr : r ∈ Ioo 0 R) : HasDerivAt F (H r) r := by
    have hh := (((radialMassFlux_hasDerivAt n z hX hz r hr.1).ofReal_comp.mul
      (hf.differentiable (by norm_num) r).hasDerivAt.star).mul
      (hg.differentiable (by norm_num) r).hasDerivAt)
    apply hh.congr_deriv
    dsimp only [H,c,Pi.mul_apply]
    push_cast
    ring
  have ht := spectralClassicalFlux_continuous_test R hR F H (fun _ => 1) hFc hHc hd
    (by simp [F,radialMassFlux,radialMassDensity]) contDiff_const
  simp only [deriv_const,star_one,star_zero,zero_mul,one_mul,intervalIntegral.integral_zero,zero_add] at ht
  have hpoint r : I r = ((2*V r : ℝ) : ℂ)-H r := by
    have hh := congrArg (fun x : ℂ => (radialMassDensity n z r : ℂ)*x)
      (spectralDilationCross_decomposition (radialMatchedVelocity n z r) s
        (f r) (g r) (deriv f r) (deriv g r))
    dsimp only [I,V,H,radialMassFlux,radialMatchedVelocity] at hh ⊢
    dsimp only [s,c] at hh ⊢
    push_cast at hh ⊢
    linear_combination hh
  change (∫ r in (0 : ℝ)..R, I r) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub]
  · rw [ht,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul]
  · exact (Complex.continuous_ofReal.comp_continuousOn (hVc.const_mul 2)).intervalIntegrable_of_Icc hR
  · exact hHc.intervalIntegrable_of_Icc hR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationPairingVolume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit real-part formula separates the dilation pairing into two
ordinary weighted products and the already-controlled boundary term. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_dilation_pairing_re (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (radialComplexDilationPairing n z R ((6-2*radialShootingA n)/2) f g).re =
      2*((∫ r in (0 : ℝ)..R, (radialMassFlux n z r : ℂ)*star (deriv g r)*f r).re+
        ((6-2*radialShootingA n)/2)*
          (∫ r in (0 : ℝ)..R, (radialMassDensity n z r : ℂ)*star (g r)*f r).re)-
      ((radialMassFlux n z R : ℂ)*star (f R)*g R).re := by
  have hM := (radialMassDensity_continuous n z hX hz).continuousOn (s := Icc 0 R)
  have hV := radialMassFlux_continuousOn n z hX hz R
  have hdf := hf.continuous_deriv_one
  have hdg := hg.continuous_deriv_one
  have hP : IntervalIntegrable (fun r => (radialMassFlux n z r : ℂ)*star (deriv g r)*f r) volume 0 R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR
    exact ((Complex.continuous_ofReal.comp_continuousOn hV).mul hdg.star.continuousOn).mul hf.continuous.continuousOn
  have hQ : IntervalIntegrable (fun r => (radialMassDensity n z r : ℂ)*star (g r)*f r) volume 0 R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR
    exact ((Complex.continuous_ofReal.comp_continuousOn hM).mul hg.continuous.star.continuousOn).mul hf.continuous.continuousOn
  have hPr : IntervalIntegrable (fun r => radialMassFlux n z r*(star (deriv g r)*f r).re) volume 0 R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR
    exact hV.mul (Complex.continuous_re.comp (hdg.star.mul hf.continuous)).continuousOn
  have hQr : IntervalIntegrable (fun r => radialMassDensity n z r*(star (g r)*f r).re) volume 0 R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR
    exact hM.mul (Complex.continuous_re.comp (hg.continuous.star.mul hf.continuous)).continuousOn
  have hp : (∫ r in (0 : ℝ)..R, radialMassFlux n z r*(star (deriv g r)*f r).re) =
      (∫ r in (0 : ℝ)..R, (radialMassFlux n z r : ℂ)*star (deriv g r)*f r).re := by
    calc
      _ = ∫ r in (0 : ℝ)..R, Complex.reCLM ((radialMassFlux n z r : ℂ)*star (deriv g r)*f r) := by
        apply intervalIntegral.integral_congr
        intro r _
        simp only [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
        ring
      _ = _ := Complex.reCLM.intervalIntegral_comp_comm hP
  have hq : (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(star (g r)*f r).re) =
      (∫ r in (0 : ℝ)..R, (radialMassDensity n z r : ℂ)*star (g r)*f r).re := by
    calc
      _ = ∫ r in (0 : ℝ)..R, Complex.reCLM ((radialMassDensity n z r : ℂ)*star (g r)*f r) := by
        apply intervalIntegral.integral_congr
        intro r _
        simp only [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
        ring
      _ = _ := Complex.reCLM.intervalIntegral_comp_comm hQ
  rw [radialMatched_dilation_pairing_boundary n z hX hz R hR f g hf hg]
  simp only [Complex.sub_re,Complex.ofReal_re]
  have hv : (∫ r in (0 : ℝ)..R, radialMassFlux n z r*(star (deriv g r)*f r).re+
      ((6-2*radialShootingA n)/2)*radialMassDensity n z r*(star (g r)*f r).re) =
      (∫ r in (0 : ℝ)..R, radialMassFlux n z r*(star (deriv g r)*f r).re)+
      ((6-2*radialShootingA n)/2)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*(star (g r)*f r).re) := by
    calc
      _ = ∫ r in (0 : ℝ)..R, radialMassFlux n z r*(star (deriv g r)*f r).re+
          ((6-2*radialShootingA n)/2)*(radialMassDensity n z r*(star (g r)*f r).re) := by
        apply intervalIntegral.integral_congr
        intro r _
        ring
      _ = _ := by rw [intervalIntegral.integral_add hPr (hQr.const_mul _),intervalIntegral.integral_const_mul]
  rw [hv,hp,hq]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeComponentEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Each value or radial derivative in the second component is controlled
by the full nonnegative gauge energy. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralGauge_second_component_energy_le (eta R : ℝ) (he : 0 ≤ eta) (hR : 0 ≤ R)
    (mu : ℝ → ℝ) (hmu : Continuous mu) (hm : ∀ r ∈ Icc 0 R, 0 ≤ mu r)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ r in (0 : ℝ)..R, r^11*mu r*‖g r‖^2) ≤
      (∫ r in (0 : ℝ)..R, mu r*spectralRadialEnergyDensity eta f g r) ∧
    (∫ r in (0 : ℝ)..R, r^11*mu r*‖deriv g r‖^2) ≤
      (∫ r in (0 : ℝ)..R, mu r*spectralRadialEnergyDensity eta f g r) := by
  have hc := hmu.mul (spectralRadialEnergyDensity_continuous eta f g hf hg)
  have hdg := hg.continuous_deriv (by norm_num)
  have hpoint r (hr : r ∈ Icc 0 R) :
      r^11*mu r*‖g r‖^2 ≤ mu r*spectralRadialEnergyDensity eta f g r ∧
      r^11*mu r*‖deriv g r‖^2 ≤ mu r*spectralRadialEnergyDensity eta f g r := by
    have h1 : 0 ≤ r^11*mu r*‖f r‖^2 := by have := hr.1; have := hm r hr; positivity
    have h2 : 0 ≤ r^11*mu r*‖g r‖^2 := by have := hr.1; have := hm r hr; positivity
    have h3 : 0 ≤ r^11*mu r*‖deriv f r‖^2 := by have := hr.1; have := hm r hr; positivity
    have h4 : 0 ≤ r^11*mu r*‖deriv g r‖^2 := by have := hr.1; have := hm r hr; positivity
    have h5 : 0 ≤ eta*r^9*mu r*(‖f r‖^2+‖g r‖^2) := by have := hr.1; have := hm r hr; positivity
    dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
    constructor <;> nlinarith only [h1,h2,h3,h4,h5]
  constructor
  · apply intervalIntegral.integral_mono_on hR _ (hc.intervalIntegrable 0 R)
      (fun r hr => (hpoint r hr).1)
    exact ((((continuous_id.pow 11).mul hmu).mul (hg.continuous.norm.pow 2)).intervalIntegrable 0 R)
  · apply intervalIntegral.integral_mono_on hR _ (hc.intervalIntegrable 0 R)
      (fun r hr => (hpoint r hr).2)
    exact ((((continuous_id.pow 11).mul hmu).mul (hdg.norm.pow 2)).intervalIntegrable 0 R)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedProductLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A vanishing weighted L2 factor times a bounded weighted L2 factor has
vanishing pairing. The proof uses Young's inequality on the fixed interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralNorm_young (delta : ℝ) (hd : 0 < delta) (x y : ℂ) :
    ‖x‖*‖y‖ ≤ delta*‖x‖^2+‖y‖^2/(4*delta) := by
  apply (mul_le_mul_iff_right₀ (show 0 < 4*delta by positivity)).mp
  have hc : (‖y‖^2/(4*delta))*(4*delta)=‖y‖^2 := div_mul_cancel₀ _ (by positivity)
  nlinarith only [sq_nonneg (2*delta*‖x‖-‖y‖),hc]

theorem spectralYoung_pairing_limit (a : ℕ → ℂ) (b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ delta : ℝ, 0 < delta → ∀ᶠ n in atTop, ‖a n‖ ≤ delta*B+b n/(4*delta)) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon he
  let delta := epsilon/(4*(B+1))
  have hd : 0 < delta := by dsimp only [delta] <;> positivity
  have hsmall : delta*B < epsilon/2 := by
    dsimp only [delta]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(B+1))).mpr
    nlinarith
  have ht : Tendsto (fun n => b n/(4*delta)) atTop (𝓝 0) := by
    simpa only [zero_div] using hb.div_const (4*delta)
  filter_upwards [hbound delta hd,ht.eventually (gt_mem_nhds (half_pos he))] with n hn hbn
  simpa only [dist_zero_right] using (hn.trans_lt (by linarith))

theorem spectralWeightedProduct_tendsto_zero (R C M : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (mu A : ℕ → ℝ → ℝ) (u v : ℕ → ℝ → ℂ)
    (hmu : ∀ n, ContinuousOn (mu n) (Icc 0 R)) (_hA : ∀ n, ContinuousOn (A n) (Icc 0 R))
    (hu : ∀ n, ContinuousOn (u n) (Icc 0 R)) (hv : ∀ n, ContinuousOn (v n) (Icc 0 R))
    (hmu0 : ∀ n r, r ∈ Icc 0 R → 0 ≤ mu n r)
    (hAbound : ∀ᶠ n in atTop, ∀ r ∈ Icc 0 R, |A n r| ≤ C*mu n r)
    (huBound : ∀ᶠ n in atTop, (∫ r in (0 : ℝ)..R, r^11*mu n r*‖u n r‖^2) ≤ M)
    (hvZero : Tendsto (fun n => ∫ r in (0 : ℝ)..R, r^11*mu n r*‖v n r‖^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..R, (r : ℂ)^11*(A n r : ℂ)*star (u n r)*v n r) atTop (𝓝 0) := by
  apply spectralYoung_pairing_limit _
    (fun n => C*(∫ r in (0 : ℝ)..R, r^11*mu n r*‖v n r‖^2)) (C*M) (mul_nonneg hC hM)
    (by simpa only [mul_zero] using hvZero.const_mul C)
  intro delta hd
  filter_upwards [hAbound,huBound] with n hAn hun
  let E := fun r => r^11*mu n r*‖u n r‖^2
  let V := fun r => r^11*mu n r*‖v n r‖^2
  have hEc : ContinuousOn E (Icc 0 R) := by dsimp only [E]; fun_prop
  have hVc : ContinuousOn V (Icc 0 R) := by dsimp only [V]; fun_prop
  have hpoint r (hr : r ∈ Ioc 0 R) :
      ‖(r : ℂ)^11*(A n r : ℂ)*star (u n r)*v n r‖ ≤ delta*C*E r+(C/(4*delta))*V r := by
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1.le,norm_star]
    have hm := hmu0 n r ⟨hr.1.le,hr.2⟩
    have h1 := mul_le_mul_of_nonneg_left (hAn r ⟨hr.1.le,hr.2⟩) (pow_nonneg hr.1.le 11)
    have h2 := spectralNorm_young delta hd (u n r) (v n r)
    have hh := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg hr.1.le 11) (mul_nonneg hC hm))
    dsimp only [E,V]
    first | (convert hh using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hR
    (Eventually.of_forall hpoint)
    (((hEc.const_mul (delta*C)).add (hVc.const_mul (C/(4*delta)))).intervalIntegrable_of_Icc hR)
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  · have hb := mul_le_mul_of_nonneg_left hun (mul_nonneg hd.le hC)
    dsimp only [E,V] at hi
    calc
      _ ≤ delta*C*M+(C/(4*delta))*(∫ r in (0 : ℝ)..R, r^11*mu n r*‖v n r‖^2) :=
        hi.trans (add_le_add hb le_rfl)
      _ = _ := by ring
  · exact (hEc.const_mul _).intervalIntegrable_of_Icc hR
  · exact (hVc.const_mul _).intervalIntegrable_of_Icc hR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationPairingLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! First-component L2 vanishing controls the real volume pairing; the
frequency-weighted imaginary part is entirely a vanishing boundary term. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_dilation_pairing_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (omega eta : ℕ → ℝ)
    (hw : Tendsto omega atTop atTop) (he : ∀ i, 0 ≤ eta i)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hfull : ∀ᶠ i in atTop, (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
      spectralRadialEnergyDensity (eta i) (f i) (g i) r) ≤ M)
    (hfirst : Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*‖f i r‖^2) atTop (𝓝 0))
    (hboundary : Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) atTop (𝓝 0)) :
    Tendsto (fun i => (radialComplexDilationPairing (s i) (z i) R
      ((6-2*radialShootingA (s i))/2) (f i) (g i)).re) atTop (𝓝 0) ∧
    Tendsto (fun i => omega i*(radialComplexDilationPairing (s i) (z i) R
      ((6-2*radialShootingA (s i))/2) (f i) (g i)).im) atTop (𝓝 0) := by
  let mu := fun i => radialMatchedMassFunction (s i) (z i)
  let A := fun i => radialMatchedTransportFunction (s i) (z i)
  have hmuc i : Continuous (mu i) := radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i)
  have hAc i : Continuous (A i) := radialMatchedTransportFunction_continuous (s i) (z i) (hX i) (hm i)
  have hmu0 i r (_hr : r ∈ Icc 0 R) : 0 ≤ mu i r := sq_nonneg _
  have hcomponents : ∀ᶠ i in atTop,
      (∫ r in (0 : ℝ)..R, r^11*mu i r*‖g i r‖^2) ≤ M ∧
      (∫ r in (0 : ℝ)..R, r^11*mu i r*‖deriv (g i) r‖^2) ≤ M := by
    filter_upwards [hfull] with i hi
    have h := spectralGauge_second_component_energy_le (eta i) R (he i) hR (mu i)
      (hmuc i) (hmu0 i) (f i) (g i) (hf i) (hg i)
    exact ⟨h.1.trans hi,h.2.trans hi⟩
  obtain ⟨C,hC,hA⟩ := radialMatched_uniform_transport_bound s hs z z₀ hz hX hm R hR
  have hprodA := spectralWeightedProduct_tendsto_zero R C M hR hC hM mu A
    (fun i => deriv (g i)) f (fun i => (hmuc i).continuousOn) (fun i => (hAc i).continuousOn)
    (fun i => ((hg i).continuous_deriv (by norm_num)).continuousOn)
    (fun i => (hf i).continuous.continuousOn) hmu0
    (hA.mono (fun i hi r hr => (hi r hr).2)) (hcomponents.mono (fun _ h => h.2)) hfirst
  have hprodM := spectralWeightedProduct_tendsto_zero R 1 M hR (by norm_num) hM mu mu g f
    (fun i => (hmuc i).continuousOn) (fun i => (hmuc i).continuousOn)
    (fun i => (hg i).continuous.continuousOn) (fun i => (hf i).continuous.continuousOn) hmu0
    (Eventually.of_forall (fun i r hr => by rw [abs_of_nonneg (hmu0 i r hr),one_mul]))
    (hcomponents.mono (fun _ h => h.1)) hfirst
  have hP : Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      (radialMassFlux (s i) (z i) r : ℂ)*star (deriv (g i) r)*f i r) atTop (𝓝 0) := by
    apply hprodA.congr
    intro i
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only [A]
    rw [radialMatched_mass_transport_eq (s i) (z i) (hX i) (hm i) r hr.1]
    push_cast
    ring
  have hQ : Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      (radialMassDensity (s i) (z i) r : ℂ)*star (g i r)*f i r) atTop (𝓝 0) := by
    apply hprodM.congr
    intro i
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [mu,radialMassDensity,radialMatchedMassFunction]
    push_cast
    ring
  have hshift : Tendsto (fun i => (6-2*radialShootingA (s i))/2) atTop (𝓝 (3 : ℝ)) := by
    have hc : Tendsto (fun i => (6 : ℝ)-2*radialShootingA (s i)) atTop (𝓝 (6 : ℝ)) := by
      simpa only [Function.comp_def,mul_zero,sub_zero] using
        (tendsto_const_nhds (x := (6 : ℝ))).sub ((radialShootingA_tendsto_zero.comp hs.tendsto_atTop).const_mul 2)
    convert hc.div_const 2 using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  obtain ⟨hB,hBw⟩ := radialMatched_dilation_cross_boundary_limit s hs z z₀ hz hX hm R hR omega hw f g hboundary
  have hPr := (Complex.continuous_re.tendsto 0).comp hP
  have hQr := (Complex.continuous_re.tendsto 0).comp hQ
  have hBr := (Complex.continuous_re.tendsto 0).comp hB
  have hBwi := (Complex.continuous_im.tendsto 0).comp hBw
  constructor
  · have ht := ((hPr.add (hshift.mul hQr)).const_mul 2).sub hBr
    simp only [Complex.zero_re,mul_zero,add_zero,sub_zero] at ht
    apply ht.congr
    intro i
    exact (radialMatched_dilation_pairing_re (s i) (z i) (hX i) (hm i) R hR (f i) (g i)
      ((hf i).of_le (by norm_num)) ((hg i).of_le (by norm_num))).symm
  · have ht := hBwi.neg
    simp only [Complex.zero_im,neg_zero] at ht
    apply ht.congr
    intro i
    rw [radialMatched_dilation_pairing_boundary (s i) (z i) (hX i) (hm i) R hR (f i) (g i)
      ((hf i).of_le (by norm_num)) ((hg i).of_le (by norm_num))]
    simp only [Function.comp_def,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,zero_mul,zero_sub,add_zero]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDilationEnergyLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Along the actual escaping-frequency family, the shifted dilation identity
forces the complete radial-plus-angular gradient energy to vanish. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_dilation_energy_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R M A : ℝ) (hR : innerBoundaryRadius < R) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (lam : ℕ → ℂ) (eta : ℕ → ℝ) (he : ∀ i, 0 ≤ eta i)
    (hl : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hu : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (hang : ∀ᶠ i in atTop, eta i ≤ A*(lam i).im)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hEq : ∀ i, IsRadialLogGaugeEigenpair (s i+radialInnerShootingThreshold)
      (radialMatchedEvenProfile (s i) (z i)) (eta i : ℂ) (lam i) (f i) (g i))
    (hfull : ∀ᶠ i in atTop, (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
      spectralRadialEnergyDensity (eta i) (f i) (g i) r) ≤ M)
    (hfirst : Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*‖f i r‖^2) atTop (𝓝 0))
    (hboundary : Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (lam i).im (f i) (g i) R) atTop (𝓝 0)) :
    Tendsto (fun i => radialComplexAngularForm (s i) (z i) (eta i) R (fun _ => 0) (f i)+
      radialComplexAngularForm (s i) (z i) (eta i) R (fun _ => 0) (g i)) atTop (𝓝 0) := by
  have hR0 : 0 < R := by linarith [innerBoundaryRadius_bounds.1]
  let I := fun i => radialComplexDilationPairing (s i) (z i) R
    ((6-2*radialShootingA (s i))/2) (f i) (g i)
  obtain ⟨hIr,hIi⟩ := radialMatched_dilation_pairing_limit s hs z z₀ hz hX hm R M hR0.le hM
    (fun i => (lam i).im) eta hw he f g hf hg hfull hfirst hboundary
  obtain ⟨hBf,hBg⟩ := radialMatched_dilation_boundary_limit s hs z z₀ hz hX hm R A hR hA
    (fun i => (lam i).im) eta hw he hang f g
    (fun i => (hf i).of_le (by norm_num)) (fun i => (hg i).of_le (by norm_num)) hboundary
  have hcoef : ∀ i, |(lam i).re-(6-2*radialShootingA (s i))/2| ≤ 8 := by
    intro i
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    apply abs_le.mpr
    constructor <;> linarith [hl i,hu i]
  have hreal : Tendsto (fun i => ((lam i).re-(6-2*radialShootingA (s i))/2)*(I i).re) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [Real.norm_eq_abs,norm_zero,mul_zero] using hIr.norm.const_mul 8)
    exact Eventually.of_forall (fun i => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoef i) (abs_nonneg _))
  have hcross : Tendsto (fun i => ((lam i-(((6-2*radialShootingA (s i))/2 : ℝ) : ℂ))*I i).re)
      atTop (𝓝 0) := by
    have ht := hreal.sub hIi
    simpa only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      sub_zero] using ht
  let H := fun i => ((lam i-(((6-2*radialShootingA (s i))/2 : ℝ) : ℂ))*I i).re-
    radialComplexAngularBoundary (s i) (z i) (eta i) R ((6-2*radialShootingA (s i))/2)
      (radialSpectralPressure (s i) (z i)) (f i)-
    radialComplexAngularBoundary (s i) (z i) (eta i) R ((6-2*radialShootingA (s i))/2)
      (fun _ => 0) (g i)+800*(∫ r in (0 : ℝ)..R,
        r^11*radialMatchedMassFunction (s i) (z i) r*‖f i r‖^2)
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [sub_zero,add_zero,mul_zero] using ((hcross.sub hBf).sub hBg).add (hfirst.const_mul 800)
  obtain ⟨k,hk,hbulk⟩ := radialMatched_dilation_bulk_bound
  apply squeeze_zero' (Eventually.of_forall (fun i => add_nonneg
    (radialComplexAngularForm_zero_nonneg (s i) (z i) (eta i) R (he i) hR0.le (f i))
    (radialComplexAngularForm_zero_nonneg (s i) (z i) (eta i) R (he i) hR0.le (g i)))) _
    (by simpa only [zero_div] using hH.div_const k)
  filter_upwards [hs.tendsto_atTop.eventually hbulk] with i hi
  apply (le_div_iff₀ hk).mpr
  have hb := hi (z i) (hX i) (hm i) (eta i) R (he i) hR0.le (lam i) (f i) (g i) (hf i) (hg i) (hEq i)
  simpa only [H,I,radialMassDensity,radialMatchedMassFunction,mul_comm] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeSecondTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-free gauge equation tested against an arbitrary smooth
component; choosing the first component controls its L2 mass. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralGaugeSecond_test_pairing (R : ℝ) (hR : 0 ≤ R)
    (mu A : ℝ → ℝ) (hmu : Continuous mu) (hA : Continuous A)
    (eta c lam : ℂ) (f g phi : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hphi : ContDiff ℝ 1 phi)
    (hflux : ∀ r ∈ Ioo 0 R, HasDerivAt (spectralGaugeSecondFlux mu A f g)
      (eta*(r : ℂ)^9*(mu r : ℂ)*g r+(r : ℂ)^11*(mu r : ℂ)*(c-lam)*f r) r) :
    (lam-c)*(∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (phi r)*f r) =
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (deriv phi r)*deriv g r)+
      eta*(∫ r in (0 : ℝ)..R, (r : ℂ)^9*(mu r : ℂ)*star (phi r)*g r)+
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*(A r : ℂ)*star (deriv phi r)*f r)-
      star (phi R)*spectralGaugeSecondFlux mu A f g R := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdg := hg.continuous_deriv (by norm_num)
  have hpc := hphi.continuous
  have hdpc := hphi.continuous_deriv (by norm_num)
  let F := spectralGaugeSecondFlux mu A f g
  let H := fun r : ℝ => eta*(r : ℂ)^9*(mu r : ℂ)*g r+(r : ℂ)^11*(mu r : ℂ)*(c-lam)*f r
  have hFc : Continuous F := by
    change Continuous (fun r : ℝ => (r : ℂ)^11*((mu r : ℂ)*deriv g r+(A r : ℂ)*f r))
    fun_prop
  have hHc : Continuous H := by dsimp only [H]; fun_prop
  have ht := spectralClassicalFlux_continuous_test R hR F H phi hFc.continuousOn hHc.continuousOn
    hflux (by simp [F,spectralGaugeSecondFlux]) hphi
  let D := fun r : ℝ => (r : ℂ)^11*(mu r : ℂ)*star (deriv phi r)*deriv g r
  let G := fun r : ℝ => (r : ℂ)^9*(mu r : ℂ)*star (phi r)*g r
  let T := fun r : ℝ => (r : ℂ)^11*(A r : ℂ)*star (deriv phi r)*f r
  let V := fun r : ℝ => (r : ℂ)^11*(mu r : ℂ)*star (phi r)*f r
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hGc : Continuous G := by dsimp only [G]; fun_prop
  have hTc : Continuous T := by dsimp only [T]; fun_prop
  have hVc : Continuous V := by dsimp only [V]; fun_prop
  have hp (r : ℝ) : star (deriv phi r)*F r+star (phi r)*H r =
      D r+eta*G r+T r-(lam-c)*V r := by
    dsimp only [D,G,T,V,F,H,spectralGaugeSecondFlux]
    ring
  have ht' : (∫ r in (0 : ℝ)..R, D r+eta*G r+T r-(lam-c)*V r) = star (phi R)*F R := by
    rw [← intervalIntegral.integral_add] at ht
    · simpa only [hp] using ht
    · exact (hdpc.star.mul hFc).intervalIntegrable 0 R
    · exact (hpc.star.mul hHc).intervalIntegrable 0 R
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,
    intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at ht'
  · dsimp only [D,G,T,V,F] at ht'
    linear_combination -ht'
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeFirstMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Testing the pressure-free equation against the first component yields
an inverse-frequency bound for its weighted L2 mass. -/

open Set MeasureTheory
namespace DefocusingNLS

private theorem norm_product_le_squares (x y : ℂ) : ‖x‖*‖y‖ ≤ ‖x‖^2+‖y‖^2 := by
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]

theorem spectralGaugeSecond_test_source_bound (eta r mu A C : ℝ)
    (heta : 0 ≤ eta) (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hC : 0 ≤ C) (hA : |A| ≤ C*mu)
    (f g : ℝ → ℂ) :
    ‖(r : ℂ)^11*(mu : ℂ)*star (deriv f r)*deriv g r+
      (eta : ℂ)*(r : ℂ)^9*(mu : ℂ)*star (f r)*g r+
      (r : ℂ)^11*(A : ℂ)*star (deriv f r)*f r‖ ≤
        (1+C)*mu*spectralRadialEnergyDensity eta f g r := by
  have hd := norm_product_le_squares (deriv f r) (deriv g r)
  have hv := norm_product_le_squares (f r) (g r)
  have ht := norm_product_le_squares (deriv f r) (f r)
  have hD : ‖(r : ℂ)^11*(mu : ℂ)*star (deriv f r)*deriv g r‖ ≤
      r^11*mu*(‖deriv f r‖^2+‖deriv g r‖^2) := by
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      abs_of_nonneg hmu,norm_star]
    nlinarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_nonneg hr 11) hmu)]
  have hG : ‖(eta : ℂ)*(r : ℂ)^9*(mu : ℂ)*star (f r)*g r‖ ≤
      eta*r^9*mu*(‖f r‖^2+‖g r‖^2) := by
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      abs_of_nonneg hmu,abs_of_nonneg heta,norm_star]
    nlinarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ eta*r^9*mu)]
  have hT : ‖(r : ℂ)^11*(A : ℂ)*star (deriv f r)*f r‖ ≤
      C*(r^11*mu)*(‖f r‖^2+‖deriv f r‖^2) := by
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_star]
    have hb := mul_le_mul hA ht (by positivity) (mul_nonneg hC hmu)
    have hb' := mul_le_mul_of_nonneg_left hb (pow_nonneg hr 11)
    nlinarith only [hb']
  have hn := (norm_add_le ((r : ℂ)^11*(mu : ℂ)*star (deriv f r)*deriv g r+
    (eta : ℂ)*(r : ℂ)^9*(mu : ℂ)*star (f r)*g r)
    ((r : ℂ)^11*(A : ℂ)*star (deriv f r)*f r)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  have hrest : 0 ≤ C*(r^11*mu)*(‖g r‖^2+‖deriv g r‖^2)+
      C*(eta*r^9*mu)*(‖f r‖^2+‖g r‖^2)+r^11*mu*(‖f r‖^2+‖g r‖^2) := by positivity
  dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
  nlinarith only [hn,hD,hG,hT,hrest]

theorem spectralGaugeFirst_mass_bound (R C M L : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (mu A : ℝ → ℝ) (hmu : Continuous mu) (hA : Continuous A)
    (eta c : ℝ) (heta : 0 ≤ eta) (lam : ℂ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hmu0 : ∀ r ∈ Icc 0 R, 0 ≤ mu r) (hAbound : ∀ r ∈ Icc 0 R, |A r| ≤ C*mu r)
    (hflux : ∀ r ∈ Ioo 0 R, HasDerivAt (spectralGaugeSecondFlux mu A f g)
      ((eta : ℂ)*(r : ℂ)^9*(mu r : ℂ)*g r+(r : ℂ)^11*(mu r : ℂ)*((c : ℂ)-lam)*f r) r)
    (henergy : (∫ r in (0 : ℝ)..R, mu r*spectralRadialEnergyDensity eta f g r) ≤ M)
    (hboundary : ‖star (f R)*spectralGaugeSecondFlux mu A f g R‖ ≤ L) :
    |lam.im| *(∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2) ≤ (1+C)*M+L := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdf := hf.continuous_deriv (by norm_num)
  have hdg := hg.continuous_deriv (by norm_num)
  let D := fun r : ℝ => (r : ℂ)^11*(mu r : ℂ)*star (deriv f r)*deriv g r
  let G := fun r : ℝ => (eta : ℂ)*(r : ℂ)^9*(mu r : ℂ)*star (f r)*g r
  let T := fun r : ℝ => (r : ℂ)^11*(A r : ℂ)*star (deriv f r)*f r
  let H := fun r => D r+G r+T r
  let E := fun r => mu r*spectralRadialEnergyDensity eta f g r
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hGc : Continuous G := by dsimp only [G]; fun_prop
  have hTc : Continuous T := by dsimp only [T]; fun_prop
  have hHc : Continuous H := hDc.add hGc |>.add hTc
  have hEc : Continuous E := hmu.mul (spectralRadialEnergyDensity_continuous eta f g hf hg)
  have hI : ‖∫ r in (0 : ℝ)..R, H r‖ ≤ (1+C)*M := by
    have hpoint r (hr : r ∈ Ioc 0 R) : ‖H r‖ ≤ (1+C)*E r := by
      simpa only [H,D,G,T,E,mul_assoc] using
        spectralGaugeSecond_test_source_bound eta r (mu r) (A r) C heta hr.1.le
          (hmu0 r ⟨hr.1.le,hr.2⟩) hC (hAbound r ⟨hr.1.le,hr.2⟩) f g
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hR
      (Filter.Eventually.of_forall hpoint)
      ((hEc.const_mul (1+C)).intervalIntegrable 0 R)
    rw [intervalIntegral.integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
  have ht := spectralGaugeSecond_test_pairing R hR mu A hmu hA (eta : ℂ) (c : ℂ) lam f g f hf hg
    (hf.of_le (by norm_num)) hflux
  have hmass : (∫ r in (0 : ℝ)..R, (r : ℂ)^11*(mu r : ℂ)*star (f r)*f r) =
      ((∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    have hn : star (f r)*f r = ((‖f r‖^2 : ℝ) : ℂ) := by
      simp only [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
    push_cast
    calc
      _ = (r : ℂ)^11*(mu r : ℂ)*(star (f r)*f r) := by ring
      _ = _ := by rw [hn]; push_cast <;> ring
  have hsplit : (∫ r in (0 : ℝ)..R, H r) =
      (∫ r in (0 : ℝ)..R, D r)+
      (eta : ℂ)*(∫ r in (0 : ℝ)..R, (r : ℂ)^9*(mu r : ℂ)*star (f r)*g r)+
      (∫ r in (0 : ℝ)..R, T r) := by
    dsimp only [H,G]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add]
    · rw [← intervalIntegral.integral_const_mul]
      congr 2
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hmass,← hsplit] at ht
  have hmass0 : 0 ≤ ∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2 := by
    apply intervalIntegral.integral_nonneg hR
    intro r hr
    have hm := hmu0 r hr
    have hr0 := hr.1
    positivity
  calc
    _ ≤ ‖lam-(c : ℂ)‖*(∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2) := by
      apply mul_le_mul_of_nonneg_right _ hmass0
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (lam-(c : ℂ))
    _ = ‖(lam-(c : ℂ))*((∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2 : ℝ) : ℂ)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hmass0]
    _ ≤ (1+C)*M+L := by rw [ht]; exact (norm_sub_le _ _).trans (add_le_add hI hboundary)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFirstMassLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first gauge component has vanishing weighted L2 mass along every
escaping frequency sequence with bounded energy and boundary pairing. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralFrequency_mass_limit (omega mass : ℕ → ℝ) (K : ℝ)
    (hw : Tendsto omega atTop atTop) (hm : ∀ n, 0 ≤ mass n)
    (hb : ∀ᶠ n in atTop, omega n*mass n ≤ K) :
    Tendsto mass atTop (𝓝 0) := by
  have hzero : Tendsto (fun n => K/omega n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hw).const_mul K
  apply squeeze_zero' (Eventually.of_forall hm) _ hzero
  filter_upwards [hb,hw.eventually (eventually_gt_atTop 0)] with n hn hwn
  exact (le_div_iff₀ hwn).mpr (by simpa only [mul_comm] using hn)

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hmatch

theorem radialMatched_first_mass_limit (R M L : ℝ) (hR : 0 < R)
    (lam : ℕ → ℂ) (ell : ℕ → ℕ) (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsRadialLogGaugeEigenpair (s i+radialInnerShootingThreshold)
      (radialMatchedEvenProfile (s i) (z i))
      (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (f i) (g i))
    (henergy : ∀ᶠ i in atTop, (∫ r in (0 : ℝ)..R,
      radialMatchedMassFunction (s i) (z i) r*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) ≤ M)
    (hboundary : ∀ᶠ i in atTop, ‖star (f i R)*spectralGaugeSecondFlux
      (radialMatchedMassFunction (s i) (z i)) (radialMatchedTransportFunction (s i) (z i))
      (f i) (g i) R‖ ≤ L) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*‖f i r‖^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hA⟩ := radialMatched_uniform_transport_bound s hs z z₀ hz hX hmatch R hR.le
  have hnonneg i : 0 ≤ ∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*‖f i r‖^2 := by
    apply intervalIntegral.integral_nonneg hR.le
    intro r hr
    have hr0 := hr.1
    change 0 ≤ r^11*‖radialMatchedProfile (s i) (z i) r‖^2*‖f i r‖^2
    positivity
  apply spectralFrequency_mass_limit (fun i => (lam i).im) _ ((1+C)*M+L) hw hnonneg
  filter_upwards [hA,henergy,hboundary] with i hi hei hbi
  have hbound := spectralGaugeFirst_mass_bound R C M L hR.le hC _ _
    (radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hmatch i))
    (radialMatchedTransportFunction_continuous (s i) (z i) (hX i) (hmatch i))
    ((ell i : ℝ)*(ell i+10)) (6-2*radialShootingA (s i)) (by positivity)
    (lam i) (f i) (g i) (hf i) (hg i)
    (fun r hr => (hi r hr).1.le) (fun r hr => (hi r hr).2) ?_ hei hbi
  · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hnonneg i)).trans hbound
  · intro r hr
    exact (radialMatchedGauge_flux (s i) (z i) (hX i) (hmatch i) _ (lam i)
      (f i) (g i) (hf i) (hg i) (he i) r hr.1).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialStationaryDerivativeBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The regular-origin flux formula bounds the profile derivative directly
by its source, uniformly in the large odd power. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialStationary_derivative_bound (m : ℕ) (a b R S : ℝ) (_hS : 0 ≤ S)
    (Q : ℝ → ℂ) (hQ : ContDiff ℝ 2 Q)
    (he : ∀ r ∈ Ioo 0 R, deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
      Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=oddPowerNonlinearity m (Q r))
    (hsource : ∀ r ∈ Icc 0 R, ‖radialComplexSource m a b (Q r)‖ ≤ S)
    (r : ℝ) (hr : r ∈ Ioc 0 R) : ‖deriv Q r‖ ≤ S*r/12 := by
  have hflux := radialComplexFlux_integral m a b r hr.1 Q hQ.continuous.continuousOn
    (hQ.continuous_deriv (by norm_num)).continuousOn
    (fun t _ => (hQ.deriv' (n := 1)).differentiable (by norm_num) t)
    (fun t ht => he t ⟨ht.1,ht.2.trans_le hr.2⟩)
  have hexp (t : ℝ) : ‖Complex.exp (Complex.I*(t^2/4 : ℝ))‖ = 1 := by
    simp only [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero]
  have hn : ‖radialComplexFlux Q r‖ = r^11*‖deriv Q r‖ := by
    simp only [radialComplexFlux,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr.1,hexp,mul_one]
  have hi : ‖∫ t in (0 : ℝ)..r, (t : ℂ)^11*Complex.exp (Complex.I*(t^2/4 : ℝ))*
      radialComplexSource m a b (Q t)‖ ≤ ∫ t in (0 : ℝ)..r, S*t^11 := by
    apply intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hr.1.le
    · apply Filter.Eventually.of_forall
      intro t ht
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ht.1.le,hexp,mul_one]
      exact (mul_le_mul_of_nonneg_left (hsource t ⟨ht.1.le,ht.2.trans hr.2⟩)
        (pow_nonneg ht.1.le _)).trans_eq (mul_comm _ _)
    · exact (continuous_const.mul (continuous_id.pow 11)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_const_mul,integral_pow] at hi
  norm_num only [Nat.reduceAdd,zero_pow (by norm_num : 12 ≠ 0),sub_zero] at hi
  rw [← hflux,hn] at hi
  apply (mul_le_mul_iff_right₀ (pow_pos hr.1 11)).mp
  calc
    _ = r^11*‖deriv Q r‖ := by ring
    _ ≤ S*(r^12/12) := hi
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformDerivativeBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform first-derivative bounds on a fixed ball follow from the
regular-origin stationary flux and the already proved pressure bound. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm


theorem radialMatched_uniform_derivative_bound (R : ℝ) (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ∀ r ∈ Ioc 0 R,
      ‖deriv (radialMatchedEvenProfile (s i) (z i)) r‖ ≤ D := by
  obtain ⟨c,M,hc,hM,_,hbound⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  let S := 3*Real.sqrt M
  let D := S*R/12
  have hS : 0 ≤ S := by dsimp only [S] <;> positivity
  have hD : 0 ≤ D := by dsimp only [D] <;> positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound,hs.tendsto_atTop.eventually radialMatched_global_pressure_bound] with i hi hp
  let Q := radialMatchedEvenProfile (s i) (z i)
  have hQ : ContDiff ℝ 2 Q := (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hQbound r (hr : r ∈ Icc 0 R) : ‖Q r‖ ≤ Real.sqrt M := by
    apply (Real.le_sqrt (norm_nonneg _) hM).mpr
    have hb := (hi r hr).2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb
    simpa only [Q,radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using hb
  have hsource r (hr : r ∈ Icc 0 R) :
      ‖radialComplexSource (s i+radialInnerShootingThreshold) (radialShootingA (s i))
        (radialShootingB (profileMatchingParameter (z i))) (Q r)‖ ≤ S := by
    have hP : ‖Q r‖^(2*(s i+radialInnerShootingThreshold)) ≤ 1 := by
      simpa only [Q,radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using hp (z i) r hr.1
    have ha := radialShootingA_bounds (s i) (profileMatchingParameter (z i))
    have hb := (radialShooting_geometry (profileMatchingParameter (z i))).1
    have hcoef : ‖((radialShootingB (profileMatchingParameter (z i)) : ℂ)+
        Complex.I*(radialShootingA (s i) : ℂ))‖ ≤ 2 := by
      have hn := norm_add_le (radialShootingB (profileMatchingParameter (z i)) : ℂ)
        (Complex.I*(radialShootingA (s i) : ℂ))
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hn
      rw [abs_of_pos ha.1,abs_of_nonneg (by linarith [hb.1])] at hn
      linarith [ha.2,hb.2]
    have hN : ‖oddPowerNonlinearity (s i+radialInnerShootingThreshold) (Q r)‖ ≤ ‖Q r‖ := by
      rw [oddPowerNonlinearity_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_of_le_one_left (norm_nonneg _) hP
    have hs := norm_sub_le (oddPowerNonlinearity (s i+radialInnerShootingThreshold) (Q r))
      ((((radialShootingB (profileMatchingParameter (z i)) : ℂ)+Complex.I*(radialShootingA (s i) : ℂ)))*(Q r))
    change ‖radialComplexSource _ _ _ (Q r)‖ ≤ _ at hs
    rw [norm_mul] at hs
    have hp' := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (Q r))
    dsimp only [S]
    linarith [hQbound r hr]
  have he r (hr : r ∈ Ioo 0 R) := radialMatchedProfile_stationary (s i) (z i) (hX i) (hm i) r hr.1
  have heq r (hr : r ∈ Ioo 0 R) :
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(radialShootingA (s i) : ℂ)*Q r)+
        (radialShootingB (profileMatchingParameter (z i)) : ℂ)*Q r=
        oddPowerNonlinearity (s i+radialInnerShootingThreshold) (Q r) := by
    have heven := radialMatchedEvenProfile_eventuallyEq (s i) (z i) r hr.1
    simpa only [← heven.eq_of_nhds,← heven.deriv_eq,← heven.deriv.deriv_eq] using he r hr
  intro r hr
  have hd := radialStationary_derivative_bound _ _ _ R S hS Q hQ heq hsource r hr
  exact hd.trans (by dsimp only [D]; gcongr; exact hr.2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformGaugeEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Physical unit energy gives the uniform gauge energy needed for the
pressure-free cross pairing. Constants depend only on the fixed ball. -/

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

theorem radialMatched_uniform_gauge_energy (R : ℝ) (hR : 0 < R)
    (ell : ℕ → ℕ) (F G f g : ℕ → ℝ → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (hnorm : ∀ i, (∫ r in (0 : ℝ)..R,
      spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (F i) (G i) r) ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) ≤ K := by
  obtain ⟨c,M,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨D,_,hd⟩ := radialMatched_uniform_derivative_bound s hs z z₀ hz hX hm R hR
  let K := 1+D^2/c
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,hd] with i hi hdi
  have hQi : ContDiff ℝ 2 (radialMatchedEvenProfile (s i) (z i)) :=
    (radialMatchedEvenProfile_contDiff _ _ (hX i) (hm i)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hbound := spectralRadialGaugeEnergy_integral ((ell i : ℝ)*(ell i+10)) c D R hc
    (by positivity) hR.le (radialMatchedEvenProfile (s i) (z i)) (f i) (g i) (F i) (G i)
    hQi (hf i) (hg i) (hF i) (hG i) (hpair i) (fun r hr => ?_) hdi
  · have heq : (∫ r in (0 : ℝ)..R, ‖radialMatchedEvenProfile (s i) (z i) r‖^2*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) =
        (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
        spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (f i) (g i) r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      dsimp only
      rw [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1]
      rfl
    rw [heq] at hbound
    exact hbound.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm i) hK)
  · simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using (hi r hr).1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeFirstBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The same physical Cauchy energy controls the boundary term when the
pressure-free equation is tested against its first component. -/

namespace DefocusingNLS

private theorem norm_pair_product (x y : ℂ) (E : ℝ)
    (hx : ‖x‖^2 ≤ E) (hy : ‖y‖^2 ≤ E) : ‖x‖*‖y‖ ≤ E := by
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem spectralGaugeSecondFlux_first_energy_bound (mu A : ℝ → ℝ) (f g : ℝ → ℂ)
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hm : 0 ≤ mu r) (hA : |A r| ≤ C*mu r) :
    ‖star (f r)*spectralGaugeSecondFlux mu A f g r‖ ≤
      r^11*(1+C)*mu r*(spectralCoordinateEnergy (f r,g r)+
        spectralCoordinateEnergy (deriv f r,deriv g r)) := by
  let E := spectralCoordinateEnergy (f r,g r)+spectralCoordinateEnergy (deriv f r,deriv g r)
  have hfe : ‖f r‖^2 ≤ E := by
    dsimp only [E,spectralCoordinateEnergy]
    nlinarith only [sq_nonneg ‖g r‖,sq_nonneg ‖deriv f r‖,sq_nonneg ‖deriv g r‖]
  have hdge : ‖deriv g r‖^2 ≤ E := by
    dsimp only [E,spectralCoordinateEnergy]
    nlinarith only [sq_nonneg ‖f r‖,sq_nonneg ‖g r‖,sq_nonneg ‖deriv f r‖]
  have hcross1 := norm_pair_product (f r) (deriv g r) E hfe hdge
  have hcross2 := norm_pair_product (f r) (f r) E hfe hfe
  have h := norm_add_le ((mu r : ℂ)*deriv g r) ((A r : ℂ)*f r)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm] at h
  have hb := mul_le_mul_of_nonneg_left h (norm_nonneg (f r))
  have ha := mul_le_mul_of_nonneg_left hA (mul_nonneg (norm_nonneg (f r)) (norm_nonneg (f r)))
  have h1 := mul_le_mul_of_nonneg_left hcross1 hm
  have h2 := mul_le_mul_of_nonneg_left hcross2 (mul_nonneg hC hm)
  have hsum : ‖f r‖*‖(mu r : ℂ)*deriv g r+(A r : ℂ)*f r‖ ≤ (1+C)*mu r*E := by
    nlinarith only [hb,ha,h1,h2]
  have hh := mul_le_mul_of_nonneg_left hsum (pow_nonneg hr 11)
  simpa only [spectralGaugeSecondFlux,norm_mul,norm_star,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc,mul_left_comm] using hh

theorem spectralGaugeSecondFlux_first_physical_energy_bound (mu A : ℝ → ℝ)
    (Q f g F G : ℝ → ℂ) (r C c D : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hc : 0 < c)
    (hm : c ≤ ‖Q r‖^2) (hmass : mu r=‖Q r‖^2) (hA : |A r| ≤ C*mu r)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hdQ : ‖deriv Q r‖ ≤ D) :
    ‖star (f r)*spectralGaugeSecondFlux mu A f g r‖ ≤
      (1+C)*(1+D^2/c)*spectralPhysicalShellDensity F G r := by
  have hb := spectralGaugeSecondFlux_first_energy_bound mu A f g r C hr hC
    (by rw [hmass]; positivity) hA
  have he := spectralRadialGaugeEnergy_pointwise 0 c D r hc le_rfl hr Q f g F G
    hQ hf hg hp hm hdQ
  simp only [spectralRadialEnergyDensity_eq,zero_mul,add_zero] at he
  have hs := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+C)
  rw [hmass] at hb
  dsimp only [spectralCoordinateEnergy,spectralPhysicalShellDensity] at hb hs ⊢
  nlinarith only [hb,hs]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformGaugeFirstBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform physical Cauchy data give the boundary bound for the actual
pressure-free gauge equation. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_uniform_gauge_first_boundary (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (F G f g : ℕ → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (hnorm : ∀ᶠ i in atTop, spectralPhysicalShellDensity (F i) (G i) R ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
      ‖star (f i R)*spectralGaugeSecondFlux
        (radialMatchedMassFunction (s i) (z i))
        (radialMatchedTransportFunction (s i) (z i)) (f i) (g i) R‖ ≤ L := by
  obtain ⟨c,_,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨D,_,hd⟩ := radialMatched_uniform_derivative_bound s hs z z₀ hz hX hm R hR
  obtain ⟨C,hC,hA⟩ := radialMatched_uniform_transport_bound s hs z z₀ hz hX hm R hR.le
  let K := (1+C)*(1+D^2/c)
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  refine ⟨K*M,mul_nonneg hK hM,?_⟩
  filter_upwards [hb,hd,hA,hnorm] with i hi hdi hai hni
  have hmass : radialMatchedMassFunction (s i) (z i) R=
      ‖radialMatchedEvenProfile (s i) (z i) R‖^2 := by
    rw [radialMatchedEvenProfile_nonneg (s i) (z i) R hR.le]
    rfl
  have hQi := (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).differentiable
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hci : c ≤ ‖radialMatchedEvenProfile (s i) (z i) R‖^2 := by
    simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) R hR.le] using (hi R ⟨hR.le,le_rfl⟩).1
  have hbound := spectralGaugeSecondFlux_first_physical_energy_bound
    (radialMatchedMassFunction (s i) (z i)) (radialMatchedTransportFunction (s i) (z i))
    (radialMatchedEvenProfile (s i) (z i)) (f i) (g i) (F i) (G i) R C c D hR.le hC hc
    hci hmass (hai R ⟨hR.le,le_rfl⟩).2 hQi.differentiableAt
    ((hf i).differentiable (by norm_num)).differentiableAt
    ((hg i).differentiable (by norm_num)).differentiableAt
    (hpair i) (hdi R ⟨hR,le_rfl⟩)
  exact hbound.trans (mul_le_mul_of_nonneg_left hni hK)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialNormalizedFirstMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical normalization and its derived Cauchy trace bound imply
weighted L2 vanishing of the first gauge component, uniformly in angular degree. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hmatch

theorem radialMatched_normalized_first_mass_limit (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (lam : ℕ → ℂ) (ell : ℕ → ℕ) (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (F G f g : ℕ → ℝ → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (F i) (G i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r)) = (F i r,G i r))
    (hnorm : ∀ i, (∫ r in (0 : ℝ)..R,
      spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (F i) (G i) r) ≤ 1)
    (htrace : ∀ᶠ i in atTop, spectralPhysicalShellDensity (F i) (G i) R ≤ M) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      r^11*radialMatchedMassFunction (s i) (z i) r*‖f i r‖^2) atTop (𝓝 0) := by
  obtain ⟨E,_,henergy⟩ := radialMatched_uniform_gauge_energy s hs z z₀ hz hX hmatch
    R hR ell F G f g hF hG hf hg hpair hnorm
  obtain ⟨L,_,hboundary⟩ := radialMatched_uniform_gauge_first_boundary s hs z z₀ hz hX hmatch
    R M hR hM F G f g hf hg hpair htrace
  apply radialMatched_first_mass_limit s hs z z₀ hz hX hmatch R E L hR lam ell hw f g hf hg
    (fun i => ?_) henergy hboundary
  exact radialMatchedGauge_equation (s i) (z i) (hX i) (hmatch i) _ (lam i)
    (F i) (G i) (f i) (g i) (hf i) (hg i) (hpair i) (he i)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexEnergySplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full weighted H1/angular normalization splits exactly into its
zero-pressure gradient form and the two weighted value masses. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexEnergy_one_split (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(‖f r‖^2+‖deriv f r‖^2)+
      eta*radialAngularDensity n z r*‖f r‖^2) =
      radialComplexAngularForm n z eta R (fun _ => 0) f+
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖f r‖^2) := by
  have hM := radialMassDensity_continuous n z hX hz
  have hK := radialAngularDensity_continuous n z hX hz
  have hv : IntervalIntegrable (fun r => radialMassDensity n z r*‖f r‖^2) volume 0 R :=
    (hM.mul (hf.continuous.norm.pow 2)).intervalIntegrable 0 R
  have hd : IntervalIntegrable (fun r => radialMassDensity n z r*‖deriv f r‖^2) volume 0 R :=
    (hM.mul (hf.continuous_deriv_one.norm.pow 2)).intervalIntegrable 0 R
  have ha : IntervalIntegrable (fun r => radialAngularDensity n z r*‖f r‖^2) volume 0 R :=
    (hK.mul (hf.continuous.norm.pow 2)).intervalIntegrable 0 R
  rw [radialComplexAngularForm_zero_eq n z hX hz eta R f hf]
  calc
    _ = ∫ r in (0 : ℝ)..R, (radialMassDensity n z r*‖f r‖^2+
        radialMassDensity n z r*‖deriv f r‖^2)+eta*(radialAngularDensity n z r*‖f r‖^2) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hv.add hd) (ha.const_mul eta),
        intervalIntegral.integral_add hv hd,intervalIntegral.integral_const_mul]
      ring

theorem radialComplexEnergy_split (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (eta R : ℝ) (f g : ℝ → ℂ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ r in (0 : ℝ)..R, radialMatchedMassFunction n z r*spectralRadialEnergyDensity eta f g r) =
      (radialComplexAngularForm n z eta R (fun _ => 0) f+
        radialComplexAngularForm n z eta R (fun _ => 0) g)+
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖f r‖^2)+
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*‖g r‖^2) := by
  have hM := radialMassDensity_continuous n z hX hz
  have hK := radialAngularDensity_continuous n z hX hz
  have hi (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) : IntervalIntegrable (fun r =>
      radialMassDensity n z r*(‖u r‖^2+‖deriv u r‖^2)+eta*radialAngularDensity n z r*‖u r‖^2) volume 0 R := by
    have hd := hu.continuous_deriv_one
    have hc := hu.continuous
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    _ = ∫ r in (0 : ℝ)..R,
        (radialMassDensity n z r*(‖f r‖^2+‖deriv f r‖^2)+eta*radialAngularDensity n z r*‖f r‖^2)+
        (radialMassDensity n z r*(‖g r‖^2+‖deriv g r‖^2)+eta*radialAngularDensity n z r*‖g r‖^2) := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [radialMassDensity,radialAngularDensity,radialMatchedMassFunction,
        spectralRadialEnergyDensity,spectralCoordinateEnergy]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hi f hf) (hi g hg),
        radialComplexEnergy_one_split n z hX hz eta R f hf,
        radialComplexEnergy_one_split n z hX hz eta R g hg]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedGaugeBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-radius gauge changes preserve vanishing frequency-weighted Cauchy
energy under a positive mass bound and a bounded profile derivative. -/

namespace DefocusingNLS

theorem spectralWeightedGaugeBoundary_le (omega c D r : ℝ) (ho : 1 ≤ omega) (hc : 0 < c)
    (Q f g F G : ℝ → ℂ) (hQ : DifferentiableAt ℝ Q r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : c ≤ ‖Q r‖^2) (hdQ : ‖deriv Q r‖ ≤ D) :
    ‖Q r‖^2*spectralWeightedCauchyEnergy omega f g r ≤
      (1+D^2/c)*spectralWeightedCauchyEnergy omega F G r := by
  obtain ⟨hv,hd⟩ := spectralGauge_jet_identity Q f g F G r hQ hf hg hp
  have hb := (spectralGauge_energy_comparison (Q r) (deriv Q r) (f r,g r)
    (deriv f r,deriv g r) c D (omega-1) hc hm hdQ (by linarith)).2
  rw [hv,hd] at hb
  have he : 1+(omega-1)=omega := by ring
  rw [he] at hb
  dsimp only [spectralWeightedCauchyEnergy,spectralCoordinateEnergy] at hb ⊢
  nlinarith only [hb]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedGaugeBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual profiles transfer the already-proved Liouville boundary decay
to the frequency-weighted gauge Cauchy energy. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_weighted_gauge_boundary_limit (R : ℝ) (hR : 0 < R)
    (omega : ℕ → ℝ) (hw : Tendsto omega atTop atTop) (F G f g : ℕ → ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r))=(F i r,G i r))
    (henergy : Tendsto (fun i => R^11*spectralWeightedCauchyEnergy (omega i) (F i) (G i) R)
      atTop (𝓝 0)) :
    Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨D,_,hd⟩ := radialMatched_uniform_derivative_bound s hs z z₀ hz hX hm R hR
  have ht := henergy.const_mul (1+D^2/c)
  simp only [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [hw.eventually (eventually_ge_atTop 1)] with i hi
    have he := spectralWeightedCauchyEnergy_nonneg (omega i) (by linarith) (f i) (g i) R
    exact mul_nonneg (by dsimp only [radialMassDensity] <;> positivity) he
  · filter_upwards [hb,hd,hw.eventually (eventually_ge_atTop 1)] with i hi hdi hoi
    have hQi := (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).differentiable
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    have hci : c ≤ ‖radialMatchedEvenProfile (s i) (z i) R‖^2 := by
      simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) R hR.le] using (hi R ⟨hR.le,le_rfl⟩).1
    have he := spectralWeightedGaugeBoundary_le (omega i) c D R hoi hc
      (radialMatchedEvenProfile (s i) (z i)) (f i) (g i) (F i) (G i)
      hQi.differentiableAt ((hf i).differentiable (by norm_num)).differentiableAt
      ((hg i).differentiable (by norm_num)).differentiableAt (hpair i) hci (hdi R ⟨hR,le_rfl⟩)
    have he' := mul_le_mul_of_nonneg_left he (pow_nonneg hR.le 11)
    simpa only [radialMassDensity,radialMatchedEvenProfile_nonneg (s i) (z i) R hR.le,
      mul_assoc,mul_left_comm] using he'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialPoincare
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed-ball radial Poincare estimate with its boundary trace follows
from the Hardy identity at constant weight. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralComplex_radialHardy (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    16*(∫ r in (0 : ℝ)..R, r^9*‖f r‖^2) ≤
      (∫ r in (0 : ℝ)..R, r^11*‖deriv f r‖^2)+4*R^10*‖f R‖^2 := by
  have hfr : ContDiff ℝ 1 (fun r => (f r).re) := Complex.reCLM.contDiff.comp hf
  have hfi : ContDiff ℝ 1 (fun r => (f r).im) := Complex.imCLM.contDiff.comp hf
  have hr := radialHardyInequality_boundary 0 R le_rfl (by norm_num) hR _ hfr
  have hi := radialHardyInequality_boundary 0 R le_rfl (by norm_num) hR _ hfi
  simp only [radialHardyWeight,radialHardyFlux,mul_zero,Real.rpow_zero,mul_one,
    radialComplex_deriv_re f (hf.differentiable (by norm_num))] at hr
  simp only [radialHardyWeight,radialHardyFlux,mul_zero,Real.rpow_zero,mul_one,
    radialComplex_deriv_im f (hf.differentiable (by norm_num))] at hi
  have hv := spectralComplex_integral_sq R (fun r => r^9) f (continuous_id.pow 9) hf.continuous
  have hd := spectralComplex_integral_sq R (fun r => r^11) (deriv f) (continuous_id.pow 11) hf.continuous_deriv_one
  have he : 4*R^10*((f R).re^2+(f R).im^2)=4*R^10*‖f R‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith only [hr,hi,hv,hd,he]

theorem spectralRadial_weightedPoincare (R c M : ℝ) (hR : 0 ≤ R) (hc : 0 < c) (hM : 0 ≤ M)
    (mu : ℝ → ℝ) (hmu : Continuous mu)
    (hbounds : ∀ r ∈ Icc 0 R, c ≤ mu r ∧ mu r ≤ M) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    16*c*(∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2) ≤
      M*R^2*(∫ r in (0 : ℝ)..R, r^11*mu r*‖deriv f r‖^2)+4*c*M*R^12*‖f R‖^2 := by
  have hfd := hf.continuous_deriv_one
  have hfc := hf.continuous
  have h9 : Continuous (fun r : ℝ => r^9*‖f r‖^2) := by fun_prop
  have h11 : Continuous (fun r : ℝ => r^11*‖deriv f r‖^2) := by fun_prop
  have hval : Continuous (fun r : ℝ => r^11*mu r*‖f r‖^2) := by fun_prop
  have hder : Continuous (fun r : ℝ => r^11*mu r*‖deriv f r‖^2) := by fun_prop
  have hupper : (∫ r in (0 : ℝ)..R, r^11*mu r*‖f r‖^2) ≤
      M*R^2*(∫ r in (0 : ℝ)..R, r^9*‖f r‖^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR (hval.intervalIntegrable 0 R)
      ((h9.const_mul (M*R^2)).intervalIntegrable 0 R)
    intro r hr
    have hpower : r^2 ≤ R^2 := pow_le_pow_left₀ hr.1 hr.2 2
    have hbase := mul_le_mul (hbounds r hr).2 hpower (sq_nonneg r) hM
    have hh := mul_le_mul_of_nonneg_right hbase (mul_nonneg (pow_nonneg hr.1 9) (sq_nonneg ‖f r‖))
    nlinarith only [hh]
  have hlower : c*(∫ r in (0 : ℝ)..R, r^11*‖deriv f r‖^2) ≤
      (∫ r in (0 : ℝ)..R, r^11*mu r*‖deriv f r‖^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR ((h11.const_mul c).intervalIntegrable 0 R) (hder.intervalIntegrable 0 R)
    intro r hr
    have hh := mul_le_mul_of_nonneg_right (hbounds r hr).1
      (mul_nonneg (pow_nonneg hr.1 11) (sq_nonneg ‖deriv f r‖))
    nlinarith only [hh]
  have hH := spectralComplex_radialHardy R hR f hf
  have h1 := mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ 16*c)
  have h2 := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ c*M*R^2)
  have h3 := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ M*R^2)
  nlinarith only [h1,h2,h3]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedMassLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-ball Poincare estimate converts vanishing radial derivative
energy and the derived boundary trace into vanishing weighted value mass. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralWeightedPoincare_limit (R c M : ℝ) (hR : 0 ≤ R) (hc : 0 < c) (hM : 0 ≤ M)
    (mu : ℕ → ℝ → ℝ) (hmu : ∀ i, Continuous (mu i))
    (hbounds : ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R, c ≤ mu i r ∧ mu i r ≤ M)
    (f : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hder : Tendsto (fun i => ∫ r in (0 : ℝ)..R, r^11*mu i r*‖deriv (f i) r‖^2) atTop (𝓝 0))
    (htrace : Tendsto (fun i => ‖f i R‖^2) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..R, r^11*mu i r*‖f i r‖^2) atTop (𝓝 0) := by
  have ht := ((hder.const_mul (M*R^2)).add (htrace.const_mul (4*c*M*R^12))).div_const (16*c)
  simp only [mul_zero,add_zero,zero_div] at ht
  apply squeeze_zero' _ _ ht
  · filter_upwards [hbounds] with i hi
    apply intervalIntegral.integral_nonneg hR
    intro r hr
    exact mul_nonneg (mul_nonneg (pow_nonneg hr.1 11) (hc.le.trans (hi r hr).1)) (sq_nonneg _)
  · filter_upwards [hbounds] with i hi
    apply (le_div_iff₀ (by positivity : 0 < 16*c)).mpr
    have h := spectralRadial_weightedPoincare R c M hR hc hM (mu i) (hmu i) hi (f i) (hf i)
    simpa only [mul_comm] using h

theorem radialMatched_boundary_second_value_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0)
    (R : ℝ) (hR : 0 < R) (omega : ℕ → ℝ) (hw : Tendsto omega atTop atTop) (f g : ℕ → ℝ → ℂ)
    (hboundary : Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) atTop (𝓝 0)) :
    Tendsto (fun i => ‖g i R‖^2) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  have ht := hboundary.div_const (c*R^11)
  simp only [zero_div] at ht
  apply squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) _ ht
  filter_upwards [hb,hw.eventually (eventually_ge_atTop 1)] with i hi hoi
  apply (le_div_iff₀ (by positivity : 0 < c*R^11)).mpr
  have hM : c*R^11 ≤ radialMassDensity (s i) (z i) R := by
    have hh := mul_le_mul_of_nonneg_left (hi R ⟨hR.le,le_rfl⟩).1 (pow_nonneg hR.le 11)
    simpa only [radialMassDensity,mul_comm] using hh
  have hE : ‖g i R‖^2 ≤ spectralWeightedCauchyEnergy (omega i) (f i) (g i) R := by
    dsimp only [spectralWeightedCauchyEnergy]
    nlinarith [mul_nonneg (show 0 ≤ omega i by linarith) (sq_nonneg ‖f i R‖),
      sq_nonneg ‖g i R‖,sq_nonneg ‖deriv (f i) R‖,sq_nonneg ‖deriv (g i) R‖]
  have hh := mul_le_mul hM hE (sq_nonneg _) (by dsimp only [radialMassDensity] <;> positivity)
  simpa only [mul_comm] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialGaugeEnergyUpper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The reverse norm comparison transfers vanishing gauge H1/angular energy
back to the physical normalization. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralGauge_weighted_energy_upper (Q dQ : ℂ) (x dx : ℂ × ℂ) (c D w v : ℝ)
    (hc : 0 < c) (hm : c ≤ ‖Q‖^2) (hdQ : ‖dQ‖ ≤ D) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    w*(spectralCoordinateEnergy (spectralGaugeColumns Q x)+
        spectralCoordinateEnergy (spectralGaugeColumns Q dx+spectralGaugeColumns dQ x))+
        v*spectralCoordinateEnergy (spectralGaugeColumns Q x) ≤
      (4+4*D^2/c)*(w*‖Q‖^2*(spectralCoordinateEnergy x+spectralCoordinateEnergy dx)+
        v*‖Q‖^2*spectralCoordinateEnergy x) := by
  have hbase := (spectralGauge_energy_comparison Q dQ x dx c D 0 hc hm hdQ le_rfl).1
  simp only [add_zero,one_mul] at hbase
  have hvalue : spectralCoordinateEnergy (spectralGaugeColumns Q x) ≤
      (4+4*D^2/c)*‖Q‖^2*spectralCoordinateEnergy x := by
    rw [spectralGaugeColumns_energy]
    have hp : 0 ≤ ‖Q‖^2*spectralCoordinateEnergy x :=
      mul_nonneg (sq_nonneg _) (spectralCoordinateEnergy_nonneg _)
    have hk : 0 ≤ 4*D^2/c := by positivity
    nlinarith only [hp,mul_nonneg hk hp]
  have h1 := mul_le_mul_of_nonneg_left hbase hw
  have h2 := mul_le_mul_of_nonneg_left hvalue hv
  nlinarith only [h1,h2]

theorem spectralRadialGaugeEnergy_upper_pointwise (eta c D r : ℝ) (hc : 0 < c)
    (heta : 0 ≤ eta) (hr : 0 ≤ r) (Q f g F G : ℝ → ℂ)
    (hQ : DifferentiableAt ℝ Q r) (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : c ≤ ‖Q r‖^2) (hdQ : ‖deriv Q r‖ ≤ D) :
    spectralRadialEnergyDensity eta F G r ≤
      (4+4*D^2/c)*(‖Q r‖^2*spectralRadialEnergyDensity eta f g r) := by
  obtain ⟨hv,hd⟩ := spectralGauge_jet_identity Q f g F G r hQ hf hg hp
  have h := spectralGauge_weighted_energy_upper (Q r) (deriv Q r) (f r,g r)
    (deriv f r,deriv g r) c D (r^11) (eta*r^9) hc hm hdQ (by positivity) (by positivity)
  rw [hv,hd] at h
  dsimp only [spectralRadialEnergyDensity]
  nlinarith only [h]

theorem spectralRadialGaugeEnergy_upper_integral (eta c D R : ℝ) (hc : 0 < c)
    (heta : 0 ≤ eta) (hR : 0 ≤ R) (Q f g F G : ℝ → ℂ)
    (hQ : ContDiff ℝ 2 Q) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hp : ∀ t, (Q t*(f t+Complex.I*g t),star (Q t)*(f t-Complex.I*g t))=(F t,G t))
    (hm : ∀ r ∈ Icc 0 R, c ≤ ‖Q r‖^2) (hdQ : ∀ r ∈ Ioc 0 R, ‖deriv Q r‖ ≤ D) :
    (∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity eta F G r) ≤
      (4+4*D^2/c)*(∫ r in (0 : ℝ)..R, ‖Q r‖^2*spectralRadialEnergyDensity eta f g r) := by
  have hleft := spectralRadialEnergyDensity_continuous eta F G hF hG
  have hright := (hQ.continuous.norm.pow 2).mul (spectralRadialEnergyDensity_continuous eta f g hf hg)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hR (hleft.intervalIntegrable _ _) ((hright.const_mul _).intervalIntegrable _ _)
  intro r hr
  by_cases hz : r=0
  · simp [hz,spectralRadialEnergyDensity]
  · exact spectralRadialGaugeEnergy_upper_pointwise eta c D r hc heta hr.1 Q f g F G
      (hQ.differentiable (by norm_num)).differentiableAt
      (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt hp (hm r hr)
      (hdQ r ⟨lt_of_le_of_ne hr.1 (Ne.symm hz),hr.2⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVanishingEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing gradient energy and weighted boundary data imply vanishing full
gauge energy, and the inverse gauge comparison gives vanishing physical energy. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatched_gradient_to_energy_limit (R : ℝ) (hR : 0 < R)
    (omega eta : ℕ → ℝ) (hw : Tendsto omega atTop atTop) (he : ∀ i, 0 ≤ eta i)
    (f g : ℕ → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hgradient : Tendsto (fun i => radialComplexAngularForm (s i) (z i) (eta i) R (fun _ => 0) (f i)+
      radialComplexAngularForm (s i) (z i) (eta i) R (fun _ => 0) (g i)) atTop (𝓝 0))
    (hfirst : Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      radialMassDensity (s i) (z i) r*‖f i r‖^2) atTop (𝓝 0))
    (hboundary : Tendsto (fun i => radialMassDensity (s i) (z i) R*
      spectralWeightedCauchyEnergy (omega i) (f i) (g i) R) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
      spectralRadialEnergyDensity (eta i) (f i) (g i) r) atTop (𝓝 0) := by
  have hder : Tendsto (fun i => ∫ r in (0 : ℝ)..R,
      radialMassDensity (s i) (z i) r*‖deriv (g i) r‖^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun i => ?_)) (Eventually.of_forall (fun i => ?_)) hgradient
    · apply intervalIntegral.integral_nonneg hR.le
      intro r hr
      have hr0 := hr.1
      dsimp only [radialMassDensity]
      positivity
    · have hAf : 0 ≤ radialComplexAngularForm (s i) (z i) (eta i) R (fun _ => 0) (f i) :=
        radialComplexAngularForm_zero_nonneg _ _ _ _ (he i) hR.le _
      have hA : 0 ≤ ∫ r in (0 : ℝ)..R, radialAngularDensity (s i) (z i) r*‖g i r‖^2 := by
        apply intervalIntegral.integral_nonneg hR.le
        intro r hr
        have hr0 := hr.1
        dsimp only [radialAngularDensity]
        positivity
      have hG := radialComplexAngularForm_zero_eq (s i) (z i) (hX i) (hm i) (eta i) R (g i) (hg i)
      nlinarith only [hAf,hG,mul_nonneg (he i) hA]
  have htrace := radialMatched_boundary_second_value_limit s hs z z₀ hz hX hm R hR omega hw f g hboundary
  obtain ⟨c,M,hc,hM,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  have hb' : ∀ᶠ i in atTop, ∀ r ∈ Icc 0 R,
      c ≤ radialMatchedMassFunction (s i) (z i) r ∧ radialMatchedMassFunction (s i) (z i) r ≤ M := by
    filter_upwards [hb] with i hi r hr
    exact ⟨(hi r hr).1,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs,radialMatchedMassFunction] using (hi r hr).2)⟩
  have hsecond := spectralWeightedPoincare_limit R c M hR.le hc hM
    (fun i => radialMatchedMassFunction (s i) (z i))
    (fun i => radialMatchedMassFunction_continuous (s i) (z i) (hX i) (hm i)) hb' g hg hder htrace
  have ht := (hgradient.add hfirst).add hsecond
  simp only [add_zero] at ht
  apply ht.congr
  intro i
  exact (radialComplexEnergy_split (s i) (z i) (hX i) (hm i) (eta i) R (f i) (g i) (hf i) (hg i)).symm

theorem radialMatched_vanishing_physical_energy (R : ℝ) (hR : 0 < R) (eta : ℕ → ℝ)
    (he : ∀ i, 0 ≤ eta i) (F G f g : ℕ → ℝ → ℂ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpair : ∀ i r, (radialMatchedEvenProfile (s i) (z i) r*(f i r+Complex.I*g i r),
      star (radialMatchedEvenProfile (s i) (z i) r)*(f i r-Complex.I*g i r))=(F i r,G i r))
    (henergy : Tendsto (fun i => ∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
      spectralRadialEnergyDensity (eta i) (f i) (g i) r) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity (eta i) (F i) (G i) r) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,_,hb⟩ := radialMatched_uniform_weight_bounds s hs z z₀ hz hX hm R
  obtain ⟨D,_,hd⟩ := radialMatched_uniform_derivative_bound s hs z z₀ hz hX hm R hR
  have ht := henergy.const_mul (4+4*D^2/c)
  simp only [mul_zero] at ht
  have hnonneg i : 0 ≤ ∫ r in (0 : ℝ)..R, spectralRadialEnergyDensity (eta i) (F i) (G i) r := by
    apply intervalIntegral.integral_nonneg hR.le
    intro r hr
    have hr0 := hr.1
    have hei := he i
    dsimp only [spectralRadialEnergyDensity,spectralCoordinateEnergy]
    positivity
  apply squeeze_zero' (Eventually.of_forall hnonneg) _ ht
  filter_upwards [hb,hd] with i hi hdi
  have hQi : ContDiff ℝ 2 (radialMatchedEvenProfile (s i) (z i)) :=
    (radialMatchedEvenProfile_contDiff (s i) (z i) (hX i) (hm i)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hbound := spectralRadialGaugeEnergy_upper_integral (eta i) c D R hc (he i) hR.le
    (radialMatchedEvenProfile (s i) (z i)) (f i) (g i) (F i) (G i) hQi (hf i) (hg i) (hF i) (hG i)
    (hpair i) (fun r hr => ?_) hdi
  · have heq : (∫ r in (0 : ℝ)..R, ‖radialMatchedEvenProfile (s i) (z i) r‖^2*
        spectralRadialEnergyDensity (eta i) (f i) (g i) r) =
        (∫ r in (0 : ℝ)..R, radialMatchedMassFunction (s i) (z i) r*
        spectralRadialEnergyDensity (eta i) (f i) (g i) r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      dsimp only
      rw [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1]
      rfl
    simpa only [heq] using hbound
  · simpa only [radialMatchedEvenProfile_nonneg (s i) (z i) r hr.1] using (hi r hr).1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Case II is impossible: the outgoing boundary limits, pressure-free test,
and dilation identity force a physically normalized mode to have zero energy. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_exclusion
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (C R B : ℝ) (hC : 0 ≤ C) (hR : innerBoundaryRadius < R) (hRB : R < B) (hCR : 2*C ≤ R^2)
    (hangular : ∀ᶠ i in atTop, (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im)
    (F G : ℕ → ℝ → ℂ) (hF : ∀ i, ContDiff ℝ 2 (F i)) (hG : ∀ i, ContDiff ℝ 2 (G i))
    (he : ∀ i, IsHarmonicRadialEigenpair (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold)
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i) (F i) (G i))
    (hbounded : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(F i r,G i r)‖ ≤ M)
    (hL2f : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (F i) r‖^2) (Ioi 0))
    (hL2g : ∀ i, IntegrableOn (fun r => r^11*‖iteratedDeriv N (G i) r‖^2) (Ioi 0))
    (hnorm : ∀ i, (∫ r in (0 : ℝ)..B,
      spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) (F i) (G i) r)=1) : False := by
  have hB : 0 < B := by linarith [innerBoundaryRadius_bounds.1]
  obtain ⟨φ,hφ,hpv,hmv,hpd,hmd⟩ := spectralMatched_caseII_normalized_boundary s hs z z0 hz hX hmatch
    N hN lam ell hhalf hupper hw C R B hC hR hRB hCR hangular F G hF hG he hbounded hL2f hL2g
    (fun i => (hnorm i).le)
  have hphys := spectralPhysicalLiouvillePair_weighted_energy_limit B hB (fun i => (lam (φ i)).im)
    (hw.comp hφ.tendsto_atTop) (F ∘ φ) (G ∘ φ) hpv hmv hpd hmd
  have hjet : ∀ i, ∃ f g : ℝ → ℂ, ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      ∀ r, (radialMatchedEvenProfile (s (φ i)) (z (φ i)) r*(f r+Complex.I*g r),
        star (radialMatchedEvenProfile (s (φ i)) (z (φ i)) r)*(f r-Complex.I*g r))=(F (φ i) r,G (φ i) r) := by
    intro i
    obtain ⟨f,g,hf,hg,_,_,_,_,_,hp,_⟩ := radialMatchedGaugeJet 2 (by norm_num)
      (s (φ i)) (ell (φ i)) (z (φ i)) (hX (φ i)) (hmatch (φ i)) B hB
      (F (φ i)) (G (φ i)) (hF (φ i)) (hG (φ i))
    exact ⟨f,g,hf,hg,hp⟩
  choose f g hf hg hp using hjet
  have hbe := radialMatched_weighted_gauge_boundary_limit (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B hB (fun i => (lam (φ i)).im) (hw.comp hφ.tendsto_atTop) (F ∘ φ) (G ∘ φ) f g hf hg hp hphys
  have htrace : ∀ᶠ i in atTop, spectralPhysicalShellDensity (F (φ i)) (G (φ i)) B ≤ 1 := by
    filter_upwards [(hw.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1),
      hphys.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))] with i hi hei
    have hp0 : 0 ≤ B^11*((lam (φ i)).im-1)*(‖F (φ i) B‖^2+‖G (φ i) B‖^2) := by positivity
    dsimp only [Function.comp_def,spectralWeightedCauchyEnergy,spectralPhysicalShellDensity] at hei ⊢
    nlinarith only [hp0,hei]
  have hfirst := radialMatched_normalized_first_mass_limit (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B 1 hB (by norm_num) (lam ∘ φ) (ell ∘ φ) (hw.comp hφ.tendsto_atTop)
    (F ∘ φ) (G ∘ φ) f g (fun i => hF (φ i)) (fun i => hG (φ i)) hf hg
    (fun i => he (φ i)) hp (fun i => (hnorm (φ i)).le) htrace
  obtain ⟨M,hM,hfull⟩ := radialMatched_uniform_gauge_energy (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B hB (ell ∘ φ) (F ∘ φ) (G ∘ φ) f g (fun i => hF (φ i)) (fun i => hG (φ i)) hf hg hp
    (fun i => (hnorm (φ i)).le)
  have hEq i := radialMatchedGauge_equation (s (φ i)) (z (φ i)) (hX (φ i)) (hmatch (φ i))
    (((ell (φ i) : ℝ)*(ell (φ i)+10) : ℝ) : ℂ) (lam (φ i)) (F (φ i)) (G (φ i))
    (f i) (g i) (hf i) (hg i) (hp i) (he (φ i))
  have hangular' : ∀ᶠ i in atTop, (ell (φ i) : ℝ)*(ell (φ i)+10) ≤ C*(lam (φ i)).im :=
    (hφ.tendsto_atTop.eventually hangular).mono (fun i hi => by linarith)
  have hgrad := radialMatched_dilation_energy_limit (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B M C (hR.trans hRB) hM hC (lam ∘ φ) (fun i => (ell (φ i) : ℝ)*(ell (φ i)+10))
    (fun _ => by positivity) (fun i => hhalf (φ i)) (fun i => hupper (φ i)) (hw.comp hφ.tendsto_atTop)
    hangular' f g hf hg hEq hfull hfirst hbe
  have hzero := radialMatched_gradient_to_energy_limit (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B hB (fun i => (lam (φ i)).im) (fun i => (ell (φ i) : ℝ)*(ell (φ i)+10))
    (hw.comp hφ.tendsto_atTop) (fun _ => by positivity) f g
    (fun i => (hf i).of_le (by norm_num)) (fun i => (hg i).of_le (by norm_num)) hgrad hfirst hbe
  have hzphys := radialMatched_vanishing_physical_energy (s ∘ φ) (hs.comp hφ)
    (z ∘ φ) z0 (hz.comp hφ.tendsto_atTop) (fun i => hX (φ i)) (fun i => hmatch (φ i))
    B hB (fun i => (ell (φ i) : ℝ)*(ell (φ i)+10)) (fun _ => by positivity)
    (F ∘ φ) (G ∘ φ) f g (fun i => hF (φ i)) (fun i => hG (φ i)) hf hg hp hzero
  have hbad : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,hnorm] using hzphys
  have h10 : (1 : ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds hbad
  norm_num at h10

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIModes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Case II excludes nonzero radial modes after fixed-ball unit-energy
normalization. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_modes
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (C R B : ℝ) (hC : 0 ≤ C) (hR : innerBoundaryRadius < R) (hRB : R < B) (hCR : 2*C ≤ R^2)
    (hangular : ∀ᶠ i in atTop, (ell i : ℝ)*(ell i+10)+99/4 ≤ C*(lam i).im)
    (mode : ∀ i, RadialSpectralMode (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold) N
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i)) : False := by
  have hB : 0 < B := by linarith [innerBoundaryRadius_bounds.1]
  have hv : ∀ i, ∃ v : RadialSpectralMode (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold) N
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i),
      (∫ r in (0 : ℝ)..B, spectralRadialEnergyDensity ((ell i : ℝ)*(ell i+10)) v.first v.second r)=1 := by
    intro i
    apply (mode i).normalized (by positivity) _ B hB
    exact (radialMatchedProfile_differentiable (s i) (z i) (hX i) (hmatch i)).continuous.continuousOn
  choose v hv using hv
  exact spectralMatched_caseII_exclusion s hs z z0 hz hX hmatch N hN lam ell hhalf hupper hw
    C R B hC hR hRB hCR hangular (fun i => (v i).first) (fun i => (v i).second)
    (fun i => (v i).first_c2) (fun i => (v i).second_c2) (fun i => (v i).equation)
    (fun i => (v i).bounded) (fun i => (v i).first_top) (fun i => (v i).second_top) hv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedCaseIIRatio
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded angular-to-frequency ratio is impossible for an escaping
frequency family of nonzero regular outgoing modes. All radii are constructed. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_caseII_bounded_ratio
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hw : Tendsto (fun i => (lam i).im) atTop atTop)
    (C : ℝ) (hC : 0 ≤ C)
    (hratio : ∀ i, ((ell i : ℝ)*(ell i+10))/(1+(lam i).im) ≤ C)
    (mode : ∀ i, RadialSpectralMode (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold) N
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i)) : False := by
  let A := 2*C+25
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  let R := innerBoundaryRadius+2*A+2
  have hR : innerBoundaryRadius < R := by dsimp only [R] <;> linarith
  have hR1 : 1 ≤ R := by dsimp only [R] <;> linarith [innerBoundaryRadius_bounds.1]
  have hRA : 2*A ≤ R := by dsimp only [R] <;> linarith [innerBoundaryRadius_bounds.1]
  have hR2 : 2*A ≤ R^2 := by nlinarith
  exact spectralMatched_caseII_modes s hs z z0 hz hX hmatch N hN lam ell hhalf hupper hw
    A R (R+1) hA hR (by linarith) hR2 (spectral_bounded_ratio_caseII ell _ C hC hw hratio) mode

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMatchedEscapeExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two constructed cases exclude every escaping angular/frequency
sequence of nonzero regular outgoing modes in the counting strip. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem spectralMatched_escape_exclusion
    (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall)
    (z0 : ProfileMatchingBall) (hz : Tendsto z atTop (𝓝 z0))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hmatch : ∀ i, radialMatchingMap (s i) (z i)=0)
    (N : ℕ) (hN : 7 ≤ N) (lam : ℕ → ℂ) (ell : ℕ → ℕ)
    (hhalf : ∀ i, -(1/32 : ℝ) ≤ (lam i).re) (hupper : ∀ i, (lam i).re ≤ 4)
    (hpos : ∀ i, 0 ≤ (lam i).im)
    (hescape : Tendsto (fun i => (ell i : ℝ)+(lam i).im) atTop atTop)
    (mode : ∀ i, RadialSpectralMode (radialShootingA (s i))
      (radialShootingB (profileMatchingParameter (z i))) (s i+radialInnerShootingThreshold) N
      (radialMatchedProfile (s i) (z i)) (((ell i : ℝ)*(ell i+10) : ℝ) : ℂ) (lam i)) : False := by
  classical
  let ratio := fun i => ((ell i : ℝ)*(ell i+10))/(1+(lam i).im)
  by_cases hI : Tendsto ratio atTop atTop
  · exact spectralMatched_caseI s hs z z0 hz hX hmatch N hN lam ell hhalf hupper hpos hI
      (fun i => (mode i).first) (fun i => (mode i).second)
      (fun i => (mode i).first_c2) (fun i => (mode i).second_c2) (fun i => (mode i).equation)
      (fun i => (mode i).nonzero) (fun i => (mode i).bounded)
      (fun i => (mode i).first_top) (fun i => (mode i).second_top)
  · obtain ⟨C,hC⟩ : ∃ C : ℝ, ∃ᶠ i in atTop, ratio i < C := by
      simpa only [tendsto_atTop,not_forall,not_eventually,not_le] using hI
    obtain ⟨φ,hφ,hφC⟩ := exists_seq_forall_of_frequently hC
    obtain ⟨σ,_,hσ⟩ := strictMono_subseq_of_tendsto_atTop hφ
    let ψ := φ ∘ σ
    have hψ : StrictMono ψ := hσ
    have hbound i : ((ell (ψ i) : ℝ)*(ell (ψ i)+10))/(1+(lam (ψ i)).im) ≤ max C 0 :=
      (hφC (σ i)).le.trans (le_max_left _ _)
    have hw := spectral_bounded_ratio_frequency_growth (ell ∘ ψ) (fun i => (lam (ψ i)).im)
      (max C 0) (le_max_right _ _) (fun i => hpos (ψ i)) hbound (hescape.comp hψ.tendsto_atTop)
    exact spectralMatched_caseII_bounded_ratio (s ∘ ψ) (hs.comp hψ) (z ∘ ψ) z0
      (hz.comp hψ.tendsto_atTop) (fun i => hX (ψ i)) (fun i => hmatch (ψ i))
      N hN (lam ∘ ψ) (ell ∘ ψ) (fun i => hhalf (ψ i)) (fun i => hupper (ψ i)) hw
      (max C 0) (le_max_right _ _) hbound (fun i => mode (ψ i))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralStripBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exclusion of escaping mode sequences gives a uniform angular/frequency
bound for all sufficiently large matched powers in the counting strip. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSpectralMode_strip_bound (N : ℕ) (hN : 7 ≤ N) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ ell : ℕ, ∀ lam : ℂ,
      -(1/32 : ℝ) ≤ lam.re → lam.re ≤ 4 → 0 ≤ lam.im →
      Nonempty (RadialSpectralMode (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold) N
        (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam) →
      (ell : ℝ)+lam.im ≤ M := by
  classical
  by_contra hn
  have hbad : ∀ M : ℝ, ∃ᶠ n in atTop, ∃ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) ∧
      radialMatchingMap n z=0 ∧ ∃ ell : ℕ, ∃ lam : ℂ,
      -(1/32 : ℝ) ≤ lam.re ∧ lam.re ≤ 4 ∧ 0 ≤ lam.im ∧
      Nonempty (RadialSpectralMode (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold) N
        (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam) ∧
      M < (ell : ℝ)+lam.im := by
    simpa only [not_exists,not_eventually,not_forall,_root_.not_imp,not_le,not_not,exists_prop] using hn
  have hchoose (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ ∃ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) ∧
      radialMatchingMap n z=0 ∧ ∃ ell : ℕ, ∃ lam : ℂ,
      -(1/32 : ℝ) ≤ lam.re ∧ lam.re ≤ 4 ∧ 0 ≤ lam.im ∧
      Nonempty (RadialSpectralMode (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold) N
        (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam) ∧
      (j : ℝ) < (ell : ℝ)+lam.im := by
    obtain ⟨n,hdata,hjn⟩ := ((hbad (j : ℝ)).and_eventually (eventually_ge_atTop j)).exists
    exact ⟨n,hjn,hdata⟩
  choose s hs z hX hm ell lam hl hu hi mode hlarge using hchoose
  have hsTop : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  obtain ⟨σ,hσ,hsσ⟩ := strictMono_subseq_of_tendsto_atTop hsTop
  obtain ⟨z0,τ,hτ,hz⟩ := CompactSpace.tendsto_subseq (z ∘ σ)
  let ψ := σ ∘ τ
  have hψ : StrictMono ψ := hσ.comp hτ
  have hsz : StrictMono (s ∘ ψ) := hsσ.comp hτ
  have hz' : Tendsto (z ∘ ψ) atTop (𝓝 z0) := hz
  have hescape : Tendsto (fun i => (ell (ψ i) : ℝ)+(lam (ψ i)).im) atTop atTop := by
    apply tendsto_atTop_mono (fun i => (hlarge (ψ i)).le)
    exact tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  exact spectralMatched_escape_exclusion (s ∘ ψ) hsz (z ∘ ψ) z0 hz'
    (fun i => hX (ψ i)) (fun i => hm (ψ i)) N hN (lam ∘ ψ) (ell ∘ ψ)
    (fun i => hl (ψ i)) (fun i => hu (ψ i)) (fun i => hi (ψ i)) hescape
    (fun i => Classical.choice (mode (ψ i)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialStripClassification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The escape bound makes angular degree finite and the spectral parameter
compact, giving the full classification on the upper counting strip. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSpectralMode_strip_classification (hRou : RectangleRouche)
    (N : ℕ) (hN : 7 ≤ N) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ ell : ℕ, ∀ lam : ℂ,
      -(1/32 : ℝ) ≤ lam.re → lam.re ≤ 4 → 0 ≤ lam.im →
      Nonempty (RadialSpectralMode (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold) N
        (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam) →
      (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2) := by
  obtain ⟨M,hbound⟩ := radialMatchedSpectralMode_strip_bound N hN
  obtain ⟨B,hB⟩ := exists_nat_gt M
  let K : Set ℂ := Metric.closedBall 0 (4+max M 0)
  have hK : IsCompact K := isCompact_closedBall 0 _
  have hclasses := (eventually_all_finset (Finset.range B)).mpr
    (fun ell _ => radialMatchedSpectralMode_compact_classification hRou ell N hN K hK)
  filter_upwards [hbound,hclasses] with n hn hc z hX hz ell lam hl hu hi hmode
  have hb := hn z hX hz ell lam hl hu hi hmode
  have hell : ell < B := by exact_mod_cast (lt_of_le_of_lt (by linarith : (ell : ℝ) ≤ M) hB)
  have hmem : lam ∈ K := by
    change dist lam 0 ≤ 4+max M 0
    rw [dist_zero_right]
    have hre : |lam.re| ≤ 4 := abs_le.mpr ⟨by linarith,hu⟩
    have him : |lam.im| ≤ max M 0 := by rw [abs_of_nonneg hi]; exact (by linarith : lam.im ≤ M).trans (le_max_left _ _)
    exact (Complex.norm_le_abs_re_add_abs_im lam).trans (add_le_add hre him)
  apply hc ell (Finset.mem_range.mpr hell) z hX hz lam hmem hl
  have heq : (((ell : ℝ)*(ell+10) : ℝ) : ℂ)=(ell : ℂ)*(ell+10) := by push_cast; rfl
  simpa only [heq] using hmode

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralClassification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact conditional classification of all regular outgoing radial modes
in the counting half-plane, uniformly in every angular degree. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSpectralMode_classification (hRou : RectangleRouche)
    (N : ℕ) (hN : 7 ≤ N) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ ell : ℕ, ∀ lam : ℂ, -(1/32 : ℝ) ≤ lam.re →
      Nonempty (RadialSpectralMode (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold) N
        (radialMatchedProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam) →
      (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2) := by
  filter_upwards [radialMatchedSpectralMode_strip_classification hRou N hN,
    radialMatchedSpectralMode_re_lt_four] with n hn hu z hX hz ell lam hl hmode
  obtain ⟨u⟩ := hmode
  have heq : (((ell : ℝ)*(ell+10) : ℝ) : ℂ)=(ell : ℂ)*(ell+10) := by push_cast; rfl
  have hlu : lam.re < 4 := hu z hX hz ell N hN lam (by simpa only [heq] using u)
  by_cases hi : 0 ≤ lam.im
  · exact hn z hX hz ell lam hl hlu.le hi ⟨u⟩
  · have hci : 0 ≤ (star lam).im := by simpa only [Complex.star_def,Complex.conj_im] using neg_nonneg.mpr (le_of_not_ge hi)
    have hc := hn z hX hz ell (star lam) (by simpa using hl) (by simpa using hlu.le) hci ⟨u.conjugate⟩
    rcases hc with ⟨he,hv | hv⟩ | ⟨he,hv⟩
    · exact Or.inl ⟨he,Or.inl (by simpa using congrArg star hv)⟩
    · exact Or.inl ⟨he,Or.inr (by simpa using congrArg star hv)⟩
    · exact Or.inr ⟨he,by simpa using congrArg star hv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformModeLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform one-dimensionality of the actual symmetry radial modes -/

open Filter Topology Set

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_eventually_all_mode_lines (hRou : RectangleRouche) (N : ℕ) (hN : 7 ≤ N) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z = 0 → ∀ ell : ℕ, ∀ lam : ℂ, -(1 / 32 : ℝ) ≤ lam.re →
        RadialModeLine n z ell N lam := by
  filter_upwards [radialMatched_eventually_mode_line hRou 0 N hN 0 (by simp),
    radialMatched_eventually_mode_line hRou 0 N hN 1 (by simp),
    radialMatched_eventually_mode_line hRou 1 N hN (1 / 2) (by simp),
    radialMatchedSpectralMode_classification hRou N hN] with n h0 h1 hh hc
  intro z hX hz ell lam hl u v
  have hη : (((ell : ℝ) * (ell + 10) : ℝ) : ℂ) = (ell : ℂ) * (ell + 10) := by
    push_cast
    rfl
  have hs := hc z hX hz ell lam hl (by simpa only [hη] using Nonempty.intro u)
  rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact h0 z hX hz u v
  · exact h1 z hX hz u v
  · exact hh z hX hz u v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymmetryDimension
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual contour eigenspaces have the physical symmetry dimensions -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatched_contour_symmetry_dimensions_oai (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ (_hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (_hz : radialMatchingMap n z = 0) (N : ℕ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
    (q : HomogeneousY (radialShootingA n) N)
    (_hq : ∀ x : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q x =
      radialMatchedCartesian n z x)
    (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
      (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N))
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
      (n + radialInnerShootingThreshold) q t) P)
    (_hfin : FiniteDimensional ℂ P.range) (G : P.range →L[ℂ] P.range)
    (_hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
        (n + radialInnerShootingThreshold) q) P hcomm t = NormedSpace.exp ((t : ℝ) • G)),
      Module.finrank ℂ (Module.End.eigenspace G.toLinearMap 0) ≤ 1 ∧
      Module.finrank ℂ (Module.End.eigenspace G.toLinearMap 1) ≤ 1 ∧
      Module.finrank ℂ (Module.End.eigenspace G.toLinearMap (1 / 2)) ≤ 12 := by
  filter_upwards [radialMatchedSpectralMode_classification hRou 9 (by omega),
    radialMatched_eventually_all_mode_lines hRou 9 (by omega)] with n hc hline
  intro z hX hz N ha ha1 hk q hq P hcomm hfin G hG
  have hC (ell : ℕ) (lam : ℂ) (hlam : -(1 / 32 : ℝ) ≤ lam.re)
      (hm : Nonempty (RadialSpectralMode (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
        (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam)) :
      (ell = 0 ∧ (lam = 0 ∨ lam = 1)) ∨ (ell = 1 ∧ lam = 1 / 2) := by
    have hη : (((ell : ℝ) * (ell + 10) : ℝ) : ℂ) = (ell : ℂ) * (ell + 10) := by push_cast; rfl
    exact hc z hX hz ell lam hlam (by simpa only [hη] using hm)
  have hc0 (ell : ℕ) (hm : Nonempty (RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) 0)) : ell = 0 := by
    rcases hC ell 0 (by norm_num) hm with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · norm_num at h
  have hc1 (ell : ℕ) (hm : Nonempty (RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) 1)) : ell = 0 := by
    rcases hC ell 1 (by norm_num) hm with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · norm_num at h
  have hch (ell : ℕ) (hm : Nonempty (RadialSpectralMode (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) 9
      (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) (1 / 2))) : ell = 1 := by
    rcases hC ell (1 / 2) (by norm_num) hm with ⟨_, h | h⟩ | ⟨h, _⟩
    · norm_num at h
    · norm_num at h
    · exact h
  have hspan0 (L : PhysicalRealPolynomial →ₗ[ℝ] ℂ) (hL : ∀ _ : Fin 1, L 1 = 0)
      (p : PhysicalRealPolynomial) (hp : p.IsHomogeneous 0) : L p = 0 :=
    physicalPolynomial_zero_degree_map L (hL 0) p hp
  have hspan1 (L : PhysicalRealPolynomial →ₗ[ℝ] ℂ) (hL : ∀ j : Fin 12, L (MvPolynomial.X j) = 0)
      (p : PhysicalRealPolynomial) (hp : p.IsHomogeneous 1) : L p = 0 :=
    physicalPolynomial_one_degree_map L hL p hp
  refine ⟨?_, ?_, ?_⟩
  · have hb := homogeneous_contour_eigenspace_dimension n z hX hz N ha ha1 hk q hq P hcomm hfin G hG
      0 0 hc0 (hline z hX hz 0 0 (by norm_num)) (fun _ : Fin 1 => 1) hspan0
    simpa using hb
  · have hb := homogeneous_contour_eigenspace_dimension n z hX hz N ha ha1 hk q hq P hcomm hfin G hG
      1 0 hc1 (hline z hX hz 0 1 (by norm_num)) (fun _ : Fin 1 => 1) hspan0
    simpa using hb
  · have hb := homogeneous_contour_eigenspace_dimension n z hX hz N ha ha1 hk q hq P hcomm hfin G hG
      (1 / 2) 1 hch (hline z hX hz 1 (1 / 2) (by norm_num)) MvPolynomial.X hspan1
    simpa using hb

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatched_contour_symmetry_dimensions_oai := @OAI.DefocusingNLS.radialMatched_contour_symmetry_dimensions_oai
