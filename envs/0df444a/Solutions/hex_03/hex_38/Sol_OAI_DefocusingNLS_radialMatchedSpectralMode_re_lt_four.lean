-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedSpectralMode_re_lt_four
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:00.942759+00:00
-- url     : https://prove2.me/submissions/a39c065b-374b-4d65-8322-441997afdf3d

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
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ContinuousHalfLineBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of continuous functions with a bounded tail. -/

open Filter Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E]

theorem continuous_halfLine_bound (f : ℝ → E) (hf : Continuous f)
    (h : ∃ C : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ C) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → ‖f t‖ ≤ M := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hC
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (max T 0))).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C D,?_⟩
  intro t ht
  by_cases hTt : T ≤ t
  · exact (hT t hTt).trans (le_max_left _ _)
  · exact (hD t ⟨ht,(le_of_lt (lt_of_not_ge hTt)).trans (le_max_left _ _)⟩).trans
      (le_max_right _ _)

theorem exists_bounded_extension_nonneg (f : ℝ → E) (hf : Continuous f)
    (h : ∃ C : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ C) :
    ∃ F : ℝ →ᵇ E, ∀ t, 0 ≤ t → F t=f t := by
  obtain ⟨M,hM⟩ := continuous_halfLine_bound f hf h
  let F : ℝ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => f (max t 0)) (hf.comp (continuous_id.max continuous_const)) M
      (fun t => hM _ (le_max_right t 0))
  refine ⟨F,?_⟩
  intro t ht
  change f (max t 0)=f t
  rw [max_eq_left ht]

theorem continuous_tendsto_halfLine_bounded (f : ℝ → E) (hf : Continuous f)
    (a : E) (ha : Tendsto f atTop (nhds a)) :
    ∃ F : ℝ →ᵇ E, ∀ t, 0 ≤ t → F t=f t := by
  apply exists_bounded_extension_nonneg f hf
  refine ⟨‖a‖+1,?_⟩
  filter_upwards [ha.norm.eventually (gt_mem_nhds (show ‖a‖<‖a‖+1 by linarith))] with t ht
  exact ht.le

end DefocusingNLS

end OAI
end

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded polynomial residual data and decay after removing the exterior weight. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialResidual_apply (P : ℂ[X]) (t : ℝ) :
    boundedRadialResidual P t=(0,-boundedRadialPolynomial P t) := rfl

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward weighted integral for the two circular spectral channels. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTail_difference (κ : ℝ) (hκ : 0 < κ) (g h : CircularTailSpace) :
    ‖circularTail κ hκ g-circularTail κ hκ h‖ ≤ ‖g-h‖/κ := by
  change max ‖boundedRadialExteriorTail κ hκ g.1-boundedRadialExteriorTail κ hκ h.1‖
    ‖star (boundedRadialExteriorTail κ hκ (star g.2))-
      star (boundedRadialExteriorTail κ hκ (star h.2))‖ ≤ _
  apply max_le
  · exact (boundedRadialExteriorTail_difference κ hκ g.1 h.1).trans
      (div_le_div_of_nonneg_right (norm_fst_le (g-h)) hκ.le)
  · rw [← star_sub,norm_star]
    have hh := boundedRadialExteriorTail_difference κ hκ (star g.2) (star h.2)
    rw [← star_sub,norm_star] at hh
    exact hh.trans (div_le_div_of_nonneg_right (norm_snd_le (g-h)) hκ.le)

theorem circularTailEvaluation_sub (v w : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (v-w) t=circularTailEvaluation v t-circularTailEvaluation w t := rfl

theorem circularTail_hasDerivAt (κ : ℝ) (hκ : 0 < κ) (g : CircularTailSpace) (t : ℝ) :
    let v := circularTail κ hκ g
    HasDerivAt (circularTailEvaluation v)
      ((κ • (v.1 t)+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.1 t).2)+g.1 t),
       (κ • (v.2 t)+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+g.2 t)) t := by
  intro v
  have hp := radialExteriorTailIntegral_hasDerivAt κ ‖g.1‖ t hκ g.1
    g.1.continuous g.1.norm_coe_le_norm
  have hm := (radialExteriorTailIntegral_hasDerivAt κ ‖star g.2‖ t hκ (star g.2)
    (star g.2).continuous (star g.2).norm_coe_le_norm).star
  change HasDerivAt (fun s => v.1 s) _ t at hp
  change HasDerivAt (fun s => v.2 s) _ t at hm
  have hs (w y : ℂ × ℂ) (c : ℝ) :
      star (κ • w+(0,-Complex.I*(c : ℂ)*w.2)+star y)=
        κ • star w+(0,Complex.I*(c : ℂ)*(star w).2)+y := by
    simp only [star_add,star_smul,star_trivial,star_star]
    congr 1
    apply Prod.ext <;> simp [Prod.star_def]
  have hm' : HasDerivAt (fun s => v.2 s)
      (κ • (v.2 t)+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+g.2 t) t :=
    hm.congr_deriv (hs _ _ _)
  exact hp.prodMk hm'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coupled source fields for the two circular tail equations. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem boundedCircularSource_evaluation (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (boundedCircularSource L C hL N hN hN0 hLip v) t=
      N t (circularTailEvaluation v t) := rfl

theorem boundedCircularSource_norm (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) : ‖boundedCircularSource L C hL N hN hN0 hLip v‖ ≤ L*‖v‖+C := by
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_fst_le _).trans (circularSource_bound L C hL N hN0 hLip v t)
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_snd_le _).trans (circularSource_bound L C hL N hN0 hLip v t)

theorem boundedCircularSource_difference (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (u v : CircularTailSpace) :
    ‖boundedCircularSource L C hL N hN hN0 hLip u-
      boundedCircularSource L C hL N hN hN0 hLip v‖ ≤ L*‖u-v‖ := by
  have hb (t : ℝ) : ‖N t (circularTailEvaluation u t)-N t (circularTailEvaluation v t)‖ ≤ L*‖u-v‖ := by
    apply (hLip t _ _).trans
    apply mul_le_mul_of_nonneg_left _ hL
    rw [← circularTailEvaluation_sub]
    exact circularTailEvaluation_norm (u-v) t
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_fst_le (N t (circularTailEvaluation u t)-N t (circularTailEvaluation v t))).trans (hb t)
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro t
    exact (norm_snd_le (N t (circularTailEvaluation u t)-N t (circularTailEvaluation v t))).trans (hb t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularPicard
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled circular tail equation has a unique bounded weighted solution. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPicard_difference (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (u v : CircularTailSpace) :
    ‖circularPicard κ L C hκ hL N hN hN0 hLip u-
      circularPicard κ L C hκ hL N hN hN0 hLip v‖ ≤ (L/κ)*‖u-v‖ := by
  calc
    _ ≤ ‖boundedCircularSource L C hL N hN hN0 hLip u-
        boundedCircularSource L C hL N hN hN0 hLip v‖/κ := circularTail_difference κ hκ _ _
    _ ≤ (L*‖u-v‖)/κ := div_le_div_of_nonneg_right
      (boundedCircularSource_difference L C hL N hN hN0 hLip u v) hκ.le
    _ = _ := by ring

theorem circularPicard_contracting (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hLκ : L < κ)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ContractingWith ⟨L/κ,div_nonneg hL hκ.le⟩ (circularPicard κ L C hκ hL N hN hN0 hLip) := by
  refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
  · change L/κ < 1
    exact (div_lt_one hκ).mpr hLκ
  · intro u v
    rw [dist_eq_norm,dist_eq_norm]
    exact circularPicard_difference κ L C hκ hL N hN hN0 hLip u v

theorem existsUnique_circularTail (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L) (hLκ : L < κ)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ∃! v : CircularTailSpace, circularPicard κ L C hκ hL N hN hN0 hLip v=v := by
  let P := circularPicard κ L C hκ hL N hN hN0 hLip
  have hP := circularPicard_contracting κ L C hκ hL hLκ N hN hN0 hLip
  exact ⟨hP.fixedPoint P,hP.fixedPoint_isFixedPt,fun _ hv => hP.fixedPoint_unique hv⟩

theorem circularTail_fixedPoint_bound (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hLκ : L < κ) (hC : 0 ≤ C)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) (hv : circularPicard κ L C hκ hL N hN hN0 hLip v=v) :
    ‖v‖ ≤ C/(κ-L) := by
  have hb := circularTail_norm κ hκ (boundedCircularSource L C hL N hN hN0 hLip v)
  change ‖circularPicard κ L C hκ hL N hN hN0 hLip v‖ ≤ _ at hb
  rw [hv] at hb
  have hsource := boundedCircularSource_norm L C hL hC N hN hN0 hLip v
  have hh : κ*‖v‖ ≤ L*‖v‖+C := by
    have hh := (le_div_iff₀ hκ).mp (hb.trans (div_le_div_of_nonneg_right hsource hκ.le))
    nlinarith
  apply (le_div_iff₀ (sub_pos.mpr hLκ)).mpr
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularExistence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded weighted solution of the coupled circular differential equation. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_circular_weighted_ODE (κ L C : ℝ) (hκ : 0 < κ)
    (hL : 0 ≤ L) (hLκ : L < κ) (hC : 0 ≤ C)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖) :
    ∃ v : CircularTailSpace, ‖v‖ ≤ C/(κ-L) ∧
      circularPicard κ L C hκ hL N hN hN0 hLip v=v ∧
      ∀ t, HasDerivAt (circularTailEvaluation v)
        (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
          N t (circularTailEvaluation v t)) t := by
  obtain ⟨v,hv,_⟩ := existsUnique_circularTail κ L C hκ hL hLκ N hN hN0 hLip
  refine ⟨v,circularTail_fixedPoint_bound κ L C hκ hL hLκ hC N hN hN0 hLip v hv,hv,?_⟩
  intro t
  have hd := circularTail_hasDerivAt κ hκ (boundedCircularSource L C hL N hN hN0 hLip v) t
  change circularTail κ hκ (boundedCircularSource L C hL N hN hN0 hLip v)=v at hv
  rw [hv] at hd
  have hs := boundedCircularSource_evaluation L C hL N hN hN0 hLip v t
  apply hd.congr_deriv
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    circularTailEvaluation,circularLeadingField]
  · exact congrArg (fun y : ℂ × ℂ =>
      κ • v.1 t+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.1 t).2)+y) (congrArg Prod.fst hs)
  · exact congrArg (fun y : ℂ × ℂ =>
      κ • v.2 t+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+y) (congrArg Prod.snd hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Triangular polynomial residuals for the two circular spectral channels. -/

open Polynomial
namespace DefocusingNLS

theorem spectralPolynomialResidual_low_difference (h ν η : ℂ) (A B U V U' V' : ℂ[X])
    (k : ℕ) (hU : X^(k+1) ∣ U'-U) (hV : X^(k+1) ∣ V'-V) :
    (spectralPolynomialResidual h ν η A B U' V').coeff k-
      (spectralPolynomialResidual h ν η A B U V).coeff k=
        -h*Complex.I*((U'-U).coeff (k+1)*(k+1 : ℕ)) := by
  have he : U'.coeff k=U.coeff k := by
    have he := (X_pow_dvd_iff.mp hU) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hAU : (A*U').coeff k=(A*U).coeff k := by
    have hd : X^(k+1) ∣ A*U'-A*U := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hU A
    have he := (X_pow_dvd_iff.mp hd) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hBV : (B*V').coeff k=(B*V).coeff k := by
    have hd : X^(k+1) ∣ B*V'-B*V := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hV B
    have he := (X_pow_dvd_iff.mp hd) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,he,hAU,hBV]
  push_cast
  ring

theorem spectralPolynomialResidual_update (h ν η : ℂ) (A B U V : ℂ[X])
    (j k : ℕ) (c d : ℂ) (hk : k ≤ j) :
    (spectralPolynomialResidual h ν η A B (U+monomial (j+1) c) (V+monomial (j+1) d)).coeff k=
      (spectralPolynomialResidual h ν η A B U V).coeff k-
        if k=j then h*Complex.I*((j+1 : ℕ)*c) else 0 := by
  have hU : X^(k+1) ∣ U+monomial (j+1) c-U := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hne : j+1 ≠ i := by omega
    simp [coeff_monomial,hne]
  have hV : X^(k+1) ∣ V+monomial (j+1) d-V := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hne : j+1 ≠ i := by omega
    simp [coeff_monomial,hne]
  have he := spectralPolynomialResidual_low_difference h ν η A B U V
    (U+monomial (j+1) c) (V+monomial (j+1) d) k hU hV
  by_cases hkj : k=j
  · subst k
    simp only [coeff_monomial,ite_true, if_true,add_sub_cancel_left] at he ⊢
    linear_combination he
  · have hne : j+1 ≠ k+1 := by omega
    simp only [coeff_monomial,hne,ite_false, if_false,add_sub_cancel_left,zero_mul,mul_zero] at he
    simp only [hkj,ite_false, if_false,sub_zero]
    exact sub_eq_zero.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two normalized slow polynomial columns for the actual odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralOutgoingPolynomial_constant (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    (spectralOutgoingPolynomial νp νm η m P c j).1.coeff 0=c.1 ∧
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff 0=c.2 := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial]
  | succ j ih => simpa [spectralOutgoingPolynomial] using ih

theorem spectralOutgoingPolynomial_degree (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    (spectralOutgoingPolynomial νp νm η m P c j).1.natDegree ≤ j ∧
      (spectralOutgoingPolynomial νp νm η m P c j).2.natDegree ≤ j := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial]
  | succ j ih =>
    constructor
    · exact (natDegree_add_le _ _).trans
        (max_le (ih.1.trans (Nat.le_succ j)) (natDegree_monomial_le _))
    · exact (natDegree_add_le _ _).trans
        (max_le (ih.2.trans (Nat.le_succ j)) (natDegree_monomial_le _))

theorem spectralOutgoingPolynomial_residual (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    X^j ∣ (spectralPolynomialResidualPair νp νm η m P
      (spectralOutgoingPolynomial νp νm η m P c j)).1 ∧
    X^j ∣ (spectralPolynomialResidualPair νp νm η m P
      (spectralOutgoingPolynomial νp νm η m P c j)).2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : (j+1 : ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero j
    constructor
    · apply X_pow_dvd_iff.mpr
      intro k hk
      have hkj : k ≤ j := by omega
      change (spectralPolynomialResidual 1 νp η _ _ _ _).coeff k=0
      rw [spectralOutgoingPolynomial]
      rw [spectralPolynomialResidual_update _ _ _ _ _ _ _ j k _ _ hkj]
      by_cases he : k=j
      · subst k
        simp only [ite_true, if_true,one_mul]
        change (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).1.coeff j-
          Complex.I*((j+1 : ℕ)*((spectralPolynomialResidualPair νp νm η m P
            (spectralOutgoingPolynomial νp νm η m P c j)).1.coeff j/(Complex.I*(j+1 : ℕ))))=0
        field_simp [Complex.I_ne_zero,hj]
        ring
      · simp only [he,ite_false, if_false,sub_zero]
        exact X_pow_dvd_iff.mp ih.1 k (by omega)
    · apply X_pow_dvd_iff.mpr
      intro k hk
      have hkj : k ≤ j := by omega
      change (spectralPolynomialResidual (-1) νm η _ _ _ _).coeff k=0
      rw [spectralOutgoingPolynomial]
      rw [spectralPolynomialResidual_update _ _ _ _ _ _ _ j k _ _ hkj]
      by_cases he : k=j
      · subst k
        simp only [ite_true, if_true,neg_one_mul]
        change (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).2.coeff j-
          -Complex.I*((j+1 : ℕ)*((spectralPolynomialResidualPair νp νm η m P
            (spectralOutgoingPolynomial νp νm η m P c j)).2.coeff j/(-Complex.I*(j+1 : ℕ))))=0
        field_simp [Complex.I_ne_zero,hj]
        ring
      · simp only [he,ite_false, if_false,sub_zero]
        exact X_pow_dvd_iff.mp ih.2 k (by omega)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact evaluation of the circular polynomial residual and odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralDiagonalPolynomial_eval (m : ℕ) (P : ℂ[X]) (x : ℝ) :
    (spectralDiagonalPolynomial m P).eval (x : ℂ)=
      spectralDiagonalCoefficient m (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ)=star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [spectralDiagonalPolynomial,spectralDiagonalCoefficient,eval_mul,eval_C,eval_pow,hc]

theorem spectralCrossPolynomial_eval (m : ℕ) (P : ℂ[X]) (x : ℝ) :
    (spectralCrossPolynomial m P).eval (x : ℂ)=
      spectralCrossCoefficient m (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ)=star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [spectralCrossPolynomial,spectralCrossCoefficient,eval_mul,eval_C,eval_pow,hc]

theorem spectralPolynomialResidual_equation (h ν η : ℂ) (A B U V : ℂ[X]) (t : ℝ) :
    radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler U)) t+
      (2*ν+10)*radialExteriorPolynomialFunction (radialPolynomialEuler U) t+
      (ν*(ν+10)-η)*radialExteriorPolynomialFunction U t+
      h*Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPolynomialFunction (radialPolynomialEuler U) t-
      radialExteriorPolynomialFunction A t*radialExteriorPolynomialFunction U t-
      radialExteriorPolynomialFunction B t*radialExteriorPolynomialFunction V t=
      radialExteriorPolynomialFunction (spectralPolynomialResidual h ν η A B U V) t := by
  have he : Real.exp (2*t)*Real.exp (-2*t)=1 := by
    rw [← Real.exp_add]
    simp
  have hei : (Real.exp (2*t) : ℂ)*(Real.exp (-2*t) : ℂ)=1 := by exact_mod_cast he
  simp only [radialExteriorPolynomialFunction,spectralPolynomialResidual,eval_add,eval_sub,
    eval_mul,eval_C]
  simp only [radialPolynomialEuler,eval_mul,eval_C,eval_X]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -h*Complex.I*U.derivative.eval (Real.exp (-2*t) : ℂ)*hei

theorem spectralOutgoingPolynomial_residual_factor (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    ∃ R : ℂ[X] × ℂ[X], ∀ t : ℝ,
      radialExteriorPolynomialFunction
        (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).1 t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*radialExteriorPolynomialFunction R.1 t ∧
      radialExteriorPolynomialFunction
        (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).2 t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*radialExteriorPolynomialFunction R.2 t := by
  obtain ⟨hp,hm⟩ := spectralOutgoingPolynomial_residual νp νm η m P c j
  obtain ⟨Rp,hRp⟩ := hp
  obtain ⟨Rm,hRm⟩ := hm
  refine ⟨(Rp,Rm),?_⟩
  intro t
  constructor
  · simp only [radialExteriorPolynomialFunction,hRp,eval_mul,eval_pow,eval_X]
    congr 1
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  · simp only [radialExteriorPolynomialFunction,hRm,eval_mul,eval_pow,eval_X]
    congr 1
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientScaling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact amplitude scaling of the two circular odd-power coefficients. -/

namespace DefocusingNLS

theorem spectralDiagonalCoefficient_scale (m : ℕ) (A q : ℂ) :
    spectralDiagonalCoefficient m (A*q)=(A*star A)^m*spectralDiagonalCoefficient m q := by
  simp only [spectralDiagonalCoefficient,star_mul,mul_pow]
  ring

theorem spectralCrossCoefficient_scale (m : ℕ) (hm : 1 ≤ m) (A q : ℂ) :
    spectralCrossCoefficient m (A*q)*star A=
      (A*star A)^m*A*spectralCrossCoefficient m q := by
  have hs : (star A)^(m-1)*star A=(star A)^m := by
    rw [← pow_succ]
    congr 1
    omega
  calc
    _ = A^m*((star A)^(m-1)*star A)*A*
        ((m : ℂ)*q^(m+1)*(star q)^(m-1)) := by
      simp only [spectralCrossCoefficient,star_mul,mul_pow,pow_succ]
      ring
    _ = (A*star A)^m*A*spectralCrossCoefficient m q := by
      rw [hs,mul_pow]
      unfold spectralCrossCoefficient
      ring

theorem spectralCircularCoefficient_scale (m : ℕ) (hm : 1 ≤ m)
    (A L q v w s : ℂ) (hA : (A*star A)^m=s) :
    spectralDiagonalCoefficient m (A*q)*(A*L*v)+
      spectralCrossCoefficient m (A*q)*(star A*L*w)=
        A*L*s*(spectralDiagonalCoefficient m q*v+spectralCrossCoefficient m q*w) := by
  have hd := spectralDiagonalCoefficient_scale m A q
  have hc := spectralCrossCoefficient_scale m hm A q
  rw [hA] at hd hc
  calc
    _ = (s*spectralDiagonalCoefficient m q)*(A*L*v)+
        (spectralCrossCoefficient m (A*q)*star A)*(L*w) := by rw [hd]; ring
    _ = _ := by rw [hc]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Returning a normalized circular spectral solution to the physical radial variable. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_hasDerivAt (h ν η : ℂ) (Y : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r) (F : ℂ)
    (hY : HasDerivAt Y ((Y (Real.log r)).2,
      -(2*ν+10)*(Y (Real.log r)).2-(ν*(ν+10)-η)*(Y (Real.log r)).1-
        h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2+F) (Real.log r)) :
    HasDerivAt (spectralPhysicalJet ν Y)
      ((spectralPhysicalJet ν Y r).2,
        -(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(spectralPhysicalJet ν Y r).2-
          (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(spectralPhysicalJet ν Y r).1+
          Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)^2*F) r := by
  let A := Complex.exp (ν*(Real.log r : ℂ))
  let f := (Y (Real.log r)).1
  let g := (Y (Real.log r)).2
  let g' := -(2*ν+10)*g-(ν*(ν+10)-η)*f-
    h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*g+F
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog := Real.hasDerivAt_log hr.ne'
  have hA := (hlog.ofReal_comp.const_mul ν).cexp
  have hf := hY.fst
  have hg := hY.snd
  change HasDerivAt (fun t => (Y t).1) g (Real.log r) at hf
  change HasDerivAt (fun t => (Y t).2) g' (Real.log r) at hg
  have hfr : HasDerivAt (fun t => (Y (Real.log t)).1) (g/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hf.scomp r hlog
  have hgr : HasDerivAt (fun t => (Y (Real.log t)).2) (g'/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hg.scomp r hlog
  have hfac : HasDerivAt (fun t : ℝ => Complex.exp (ν*(Real.log t : ℂ))/(t : ℂ))
      (A*(ν-1)/(r : ℂ)^2) r := by
    refine (hA.div (hasDerivAt_id r).ofReal_comp hrC).congr_deriv (Eq.symm ?_)
    · dsimp only [A,id_eq]
      push_cast
      field_simp
  have hvalue : HasDerivAt (fun t => Complex.exp (ν*(Real.log t : ℂ))*(Y (Real.log t)).1)
      (A/(r : ℂ)*(ν*f+g)) r := by
    apply (hA.mul hfr).congr_deriv
    change A*(ν*(r⁻¹ : ℝ))*f+A*(g/(r : ℂ)) = _
    push_cast
    field_simp
  have hh := hvalue.prodMk (hfac.mul ((hfr.const_mul ν).add hgr))
  apply hh.congr_deriv
  apply Prod.ext
  · rfl
  · have hexp : Real.exp (2*Real.log r)=r^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log hr]
      ring
    change A*(ν-1)/(r : ℂ)^2*(ν*f+g)+(A/(r : ℂ))*(ν*(g/(r : ℂ))+g'/(r : ℂ)) = _
    dsimp only [spectralPhysicalJet]
    change _=-(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(A/(r : ℂ)*(ν*f+g))-
      (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(A*f)+A/(r : ℂ)^2*F
    dsimp only [g']
    rw [hexp]
    push_cast
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalCoupling
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact recovery of the coupled physical spectral equation from its normalized system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalPair_hasDerivAt (μ lam η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ → ℂ) (Y : ℝ → E₄) (r : ℝ) (hr : 0 < r)
    (hscale : (Complex.exp (μ*(Real.log r : ℂ))*
      star (Complex.exp (μ*(Real.log r : ℂ))))^m=1/(r : ℂ)^2)
    (hY : HasDerivAt Y (circularLeadingField (Real.log r) (Y (Real.log r))+
      circularBoundedField (μ-2*lam) (star μ-2*lam) η m (q (Real.log r))
        (Y (Real.log r))) (Real.log r)) :
    HasDerivAt (spectralPhysicalPair (μ-2*lam) (star μ-2*lam) Y)
      (spectralPhysicalCircularField (μ-2*lam) (star μ-2*lam) η m
        (Complex.exp (μ*(Real.log r : ℂ))*q (Real.log r)) r
        (spectralPhysicalPair (μ-2*lam) (star μ-2*lam) Y r)) r := by
  let A := Complex.exp (μ*(Real.log r : ℂ))
  let L := Complex.exp ((-2*lam)*(Real.log r : ℂ))
  have hp : Complex.exp ((μ-2*lam)*(Real.log r : ℂ))=A*L := by
    dsimp only [A,L]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hmexp : Complex.exp ((star μ-2*lam)*(Real.log r : ℂ))=star A*L := by
    dsimp only [A,L]
    rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal]
    ring
  let Fp := spectralDiagonalCoefficient m (q (Real.log r))*(Y (Real.log r)).1.1+
    spectralCrossCoefficient m (q (Real.log r))*(Y (Real.log r)).2.1
  let Fm := star (spectralDiagonalCoefficient m (q (Real.log r)))*(Y (Real.log r)).2.1+
    star (spectralCrossCoefficient m (q (Real.log r)))*(Y (Real.log r)).1.1
  have hdP : HasDerivAt (fun t => (Y t).1)
      ((Y (Real.log r)).1.2,-(2*(μ-2*lam)+10)*(Y (Real.log r)).1.2-
      ((μ-2*lam)*((μ-2*lam)+10)-η)*(Y (Real.log r)).1.1-
      (1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).1.2+Fp)
      (Real.log r) := by
    apply ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_fst']
    apply Prod.ext
    · exact zero_add _
    · change -Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).1.2+
        (-(2*(μ-2*lam)+10)*(Y (Real.log r)).1.2-
          ((μ-2*lam)*((μ-2*lam)+10)-η)*(Y (Real.log r)).1.1+
          spectralDiagonalCoefficient m (q (Real.log r))*(Y (Real.log r)).1.1+
          spectralCrossCoefficient m (q (Real.log r))*(Y (Real.log r)).2.1)=_
      dsimp only [Fp]
      ring
  have hdM : HasDerivAt (fun t => (Y t).2)
      ((Y (Real.log r)).2.2,-(2*(star μ-2*lam)+10)*(Y (Real.log r)).2.2-
      ((star μ-2*lam)*((star μ-2*lam)+10)-η)*(Y (Real.log r)).2.1-
      (-1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2.2+Fm)
      (Real.log r) := by
    apply ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_snd']
    apply Prod.ext
    · exact zero_add _
    · change Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2.2+
        (-(2*(star μ-2*lam)+10)*(Y (Real.log r)).2.2-
          ((star μ-2*lam)*((star μ-2*lam)+10)-η)*(Y (Real.log r)).2.1+
          star (spectralDiagonalCoefficient m (q (Real.log r)))*(Y (Real.log r)).2.1+
          star (spectralCrossCoefficient m (q (Real.log r)))*(Y (Real.log r)).1.1)=_
      dsimp only [Fm]
      ring
  have hsp := spectralCircularCoefficient_scale m hm A L (q (Real.log r))
    (Y (Real.log r)).1.1 (Y (Real.log r)).2.1 (1/(r : ℂ)^2) hscale
  have hsm := congrArg star (spectralCircularCoefficient_scale m hm A (star L)
    (q (Real.log r)) (star (Y (Real.log r)).2.1) (star (Y (Real.log r)).1.1)
    (1/(r : ℂ)^2) hscale)
  have hrs : star (1/(r : ℂ)^2)=1/(r : ℂ)^2 := by simp
  simp only [star_add,star_mul,star_star,hrs] at hsm
  apply ((spectralPhysicalJet_hasDerivAt 1 (μ-2*lam) η _ r hr Fp hdP).prodMk
    (spectralPhysicalJet_hasDerivAt (-1) (star μ-2*lam) η _ r hr Fm hdM)).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,Fp]
    rw [hp,hmexp]
    dsimp only [A] at hsp ⊢
    simp only [one_mul]
    linear_combination -hsp
  · rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,Fm]
    rw [hp,hmexp]
    dsimp only [A] at hsm ⊢
    linear_combination -hsm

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing Robin operator obtained from two value/derivative columns.
Only the nonzero value determinant is needed for the local construction. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTwoColumns_apply (u v z : ℂ × ℂ) :
    spectralTwoColumns u v z=z.1 • u+z.2 • v := rfl

theorem spectralValueInverse_apply_columns (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralValueInverse u v (spectralTwoColumns u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change (a*d-c*b)⁻¹*((x*a+y*b)*d+(x*c+y*d)*(-b))=x
    field_simp [h]
    ring
  · change (a*d-c*b)⁻¹*((x*a+y*b)*(-c)+(x*c+y*d)*a)=y
    field_simp [h]
    ring

theorem spectralRobinOperator_columns (u v du dv z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralRobinOperator u v du dv (spectralTwoColumns u v z)=spectralTwoColumns du dv z := by
  rw [spectralRobinOperator,ContinuousLinearMap.comp_apply,spectralValueInverse_apply_columns u v z h]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialDefect
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact transverse defect of the outgoing value plane

The two-channel second-order equation gives a closed first-order equation
for `U' - A U` whenever `A` satisfies its Riccati identity. This is the
starting point for excluding a transverse component using the actual
top-derivative L² bound.
-/

open Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousPair_fst_hasDerivAt {u : ℝ → V} {v : V} {r : ℝ}
    (h : HasDerivAt u v r) : HasDerivAt (fun t => (u t).1) v.1 r :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r h

theorem homogeneousPair_snd_hasDerivAt {u : ℝ → V} {v : V} {r : ℝ}
    (h : HasDerivAt u v r) : HasDerivAt (fun t => (u t).2) v.2 r :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r h

theorem homogeneousRadial_acceleration (νp νm eta : ℂ) (m : ℕ) (Q : ℂ)
    (r : ℝ) (z : (ℂ × ℂ) × (ℂ × ℂ)) :
    ((spectralPhysicalCircularField νp νm eta m Q r z).1.2,
      (spectralPhysicalCircularField νp νm eta m Q r z).2.2) =
      -homogeneousRadialDamping r (z.1.2, z.2.2) -
        homogeneousRadialStiffness νp νm eta m Q r (z.1.1, z.2.1) := by
  apply Prod.ext <;>
    simp only [homogeneousRadialDamping, homogeneousRadialStiffness,
      spectralTwoColumns_apply, spectralPhysicalCircularField, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals ring

theorem homogeneousComplexOperator_hasDerivAt_apply
    (A : ℝ → End) (A' : End) (u : ℝ → V) (u' : V) (r : ℝ)
    (hA : HasDerivAt A A' r) (hu : HasDerivAt u u' r) :
    HasDerivAt (fun t => A t (u t)) (A' (u r) + A r u') r := by
  have hAr := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hA
  simpa only [ContinuousLinearMap.coe_restrict_scalarsL',
    Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using hAr.clm_apply hu

theorem homogeneousRadialDefect_hasDerivAt
    (B C : End) (A : ℝ → End) (u v : ℝ → V) (r : ℝ)
    (hu : HasDerivAt u (v r) r)
    (hv : HasDerivAt v (-B (v r) - C (u r)) r)
    (hA : HasDerivAt A (-B * A r - C - A r * A r) r) :
    HasDerivAt (homogeneousRadialDefect A u v)
      (-(B + A r) (homogeneousRadialDefect A u v r)) r := by
  apply (hv.sub (homogeneousComplexOperator_hasDerivAt_apply A _ u _ r hA hu)).congr_deriv
  simp only [homogeneousRadialDefect, sub_apply, neg_apply, add_apply,
    mul_apply_eq_comp, map_sub]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerRecurrence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact finite recurrence for high physical radial derivatives

In logarithmic radius the falling Euler derivatives are represented by two
operator rows. This is an identity for the original second-order equation,
not an asymptotic ansatz for a fast solution.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousEulerRows_smooth (B C : ℝ → End) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L)) (n : ℕ) :
    ContDiffOn ℝ ∞ (homogeneousEulerRows B C n).1 (Ioi L) ∧
      ContDiffOn ℝ ∞ (homogeneousEulerRows B C n).2 (Ioi L) := by
  induction n with
  | zero => exact ⟨contDiffOn_const, contDiffOn_const⟩
  | succ n ih =>
      exact ⟨((ih.1.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).sub (ih.1.const_smul _)).sub
          (ih.2.mul hC),
        ((ih.1.add (ih.2.deriv_of_isOpen isOpen_Ioi (by simp))).sub
          (ih.2.const_smul _)).sub (ih.2.mul hB)⟩

theorem homogeneousEulerRows_identity (B C : ℝ → End) (F G : ℝ → V) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L))
    (hF : ∀ t, L < t → HasDerivAt F (G t) t)
    (hG : ∀ t, L < t → HasDerivAt G (-B t (G t) - C t (F t)) t) (n : ℕ) :
    ∀ t, L < t → homogeneousEulerDeriv F n t =
      (homogeneousEulerRows B C n).1 t (F t) +
        (homogeneousEulerRows B C n).2 t (G t) := by
  induction n with
  | zero => intro t ht; simp [homogeneousEulerDeriv, homogeneousEulerRows]
  | succ n ih =>
      intro t ht
      let S := (homogeneousEulerRows B C n).1
      let T := (homogeneousEulerRows B C n).2
      obtain ⟨hS, hT⟩ := homogeneousEulerRows_smooth B C L hB hC n
      have hSd : HasDerivAt S (deriv S t) t :=
        ((hS t ht).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hTd : HasDerivAt T (deriv T t) t :=
        ((hT t ht).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hEq : homogeneousEulerDeriv F n =ᶠ[𝓝 t]
          (fun s => S s (F s) + T s (G s)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih s hs
      have hd := ((homogeneousComplexOperator_hasDerivAt_apply S _ F _ t hSd (hF t ht)).add
        (homogeneousComplexOperator_hasDerivAt_apply T _ G _ t hTd (hG t ht))).congr_of_eventuallyEq
          hEq
      change deriv (homogeneousEulerDeriv F n) t - (n : ℝ) •
        homogeneousEulerDeriv F n t = _
      rw [hd.deriv, ih t ht]
      change _ = (deriv S t - (n : ℝ) • S t - T t * C t) (F t) +
        (S t + deriv T t - (n : ℝ) • T t - T t * B t) (G t)
      simp only [sub_apply, add_apply, smul_apply, mul_apply_eq_comp,
        map_sub, map_neg, smul_add, S, T]
      abel

/-- At each derivative order the value-row remainder is exactly the
corresponding derivative of the two outgoing columns. -/
theorem homogeneousEulerRows_outgoing_remainder
    (B C : ℝ → End) (u v du dv : ℝ → V) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L))
    (hu : ∀ t, L < t → HasDerivAt u (du t) t)
    (hv : ∀ t, L < t → HasDerivAt v (dv t) t)
    (hdu : ∀ t, L < t → HasDerivAt du (-B t (du t) - C t (u t)) t)
    (hdv : ∀ t, L < t → HasDerivAt dv (-B t (dv t) - C t (v t)) t)
    (n : ℕ) (t : ℝ) (ht : L < t) (hdet : spectralValueDet (u t) (v t) ≠ 0) :
    (homogeneousEulerRows B C n).1 t +
        (homogeneousEulerRows B C n).2 t * spectralRobinOperator (u t) (v t) (du t) (dv t) =
      spectralTwoColumns (homogeneousEulerDeriv u n t) (homogeneousEulerDeriv v n t) *
        spectralValueInverse (u t) (v t) := by
  let S := (homogeneousEulerRows B C n).1 t
  let T := (homogeneousEulerRows B C n).2 t
  let A := spectralRobinOperator (u t) (v t) (du t) (dv t)
  have hArF : A * spectralTwoColumns (u t) (v t) = spectralTwoColumns (du t) (dv t) := by
    apply ContinuousLinearMap.ext
    intro z
    exact spectralRobinOperator_columns (u t) (v t) (du t) (dv t) z hdet
  have hleft : (S + T * A) * spectralTwoColumns (u t) (v t) =
      spectralTwoColumns (homogeneousEulerDeriv u n t) (homogeneousEulerDeriv v n t) := by
    rw [add_mul, mul_assoc, hArF]
    apply ContinuousLinearMap.ext
    intro z
    simp only [add_apply, mul_apply_eq_comp, spectralTwoColumns_apply, map_add, map_smul]
    rw [homogeneousEulerRows_identity B C u du L hB hC hu hdu n t ht,
      homogeneousEulerRows_identity B C v dv L hB hC hv hdv n t ht]
    simp only [S, T, smul_add]
    abel
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := LinearMap.surjective_of_injective
    (f := (spectralTwoColumns (u t) (v t)).toLinearMap)
    (show Function.Injective (spectralTwoColumns (u t) (v t)) from
      (show Function.LeftInverse (spectralValueInverse (u t) (v t))
        (spectralTwoColumns (u t) (v t)) from
        fun z => spectralValueInverse_apply_columns (u t) (v t) z hdet).injective) x
  change ((S + T * A) * spectralTwoColumns (u t) (v t)) z = _
  rw [hleft]
  exact congrArg (spectralTwoColumns (homogeneousEulerDeriv u n t)
    (homogeneousEulerDeriv v n t)) (spectralValueInverse_apply_columns (u t) (v t) z hdet).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

namespace HasLogJetBound

variable {σ τ : ℝ} {f g : ℝ → A}

theorem mono (hf : HasLogJetBound σ f) (hστ : σ ≤ τ) : HasLogJetBound τ f := by
  refine ⟨hf.smooth, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hστ ht0)) hC)

theorem const (c : A) : HasLogJetBound 0 (fun _ : ℝ => c) := by
  refine ⟨⟨0, contDiffOn_const⟩, ?_⟩
  intro k
  refine ⟨‖c‖, norm_nonneg _, Filter.Eventually.of_forall ?_⟩
  intro t
  by_cases hk : k = 0
  · subst k
    simp
  · simp [iteratedDeriv_const, hk]

theorem zero (σ : ℝ) : HasLogJetBound σ (fun _ : ℝ => (0 : A)) := by
  refine ⟨⟨0, contDiffOn_const⟩, ?_⟩
  intro k
  exact ⟨0, le_rfl, Filter.Eventually.of_forall (fun t => by simp)⟩

theorem exponential (σ : ℝ) (c : A) :
    HasLogJetBound σ (fun t : ℝ => Real.exp (σ * t) • c) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (σ * t) • c) :=
    (contDiff_const.mul contDiff_id).exp.smul contDiff_const
  have hd (k : ℕ) : iteratedDeriv k (fun t : ℝ => Real.exp (σ * t) • c) =
      fun t => σ ^ k • (Real.exp (σ * t) • c) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [iteratedDeriv_succ, ih]
        funext t
        have hh := ((((hasDerivAt_id t).const_mul σ).exp).smul_const c).const_smul (σ ^ k)
        change HasDerivAt (fun s : ℝ => σ ^ k • (Real.exp (σ * s) • c)) _ t at hh
        rw [hh.deriv]
        simp only [id_eq, mul_one, smul_smul, pow_succ]
        congr 1
        ring
  refine ⟨⟨0, hs.contDiffOn⟩, ?_⟩
  intro k
  refine ⟨‖σ‖ ^ k * ‖c‖, mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _),
    Filter.Eventually.of_forall ?_⟩
  intro t
  rw [hd]
  simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by ring)

theorem neg (hf : HasLogJetBound σ f) : HasLogJetBound σ (fun t => -f t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.neg⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  exact ⟨C, hC, by simpa only [iteratedDeriv_fun_neg, norm_neg] using hb⟩

theorem add (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => f t + g t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  obtain ⟨M, hM⟩ := hg.smooth
  have hLf : ContDiffOn ℝ ∞ f (Ioi (max L M)) :=
    hL.mono (Ioi_subset_Ioi (le_max_left _ _))
  have hMg : ContDiffOn ℝ ∞ g (Ioi (max L M)) :=
    hM.mono (Ioi_subset_Ioi (le_max_right _ _))
  refine ⟨⟨max L M, hLf.add hMg⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  obtain ⟨D, hD, hd⟩ := hg.bound k
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hb, hd, eventually_gt_atTop (max L M)] with t ht hu htm
  rw [iteratedDeriv_fun_add
    (((hLf t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hMg t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans ((add_le_add ht hu).trans_eq (by ring))

theorem sub (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem deriv (hf : HasLogJetBound σ f) : HasLogJetBound σ (deriv f) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.deriv_of_isOpen isOpen_Ioi (by simp)⟩, ?_⟩
  intro k
  simpa only [← iteratedDeriv_succ'] using hf.bound (k + 1)

theorem smul (hf : HasLogJetBound σ f) (c : ℝ) :
    HasLogJetBound σ (fun t => c • f t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  refine ⟨⟨L, hL.const_smul c⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hb] with t ht
  simpa only [iteratedDeriv_fun_const_smul_field, norm_smul, mul_assoc] using
    mul_le_mul_of_nonneg_left ht (norm_nonneg c)

end HasLogJetBound

namespace HasLogJetBound

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
variable {σ τ : ℝ} {f g : ℝ → R}

theorem mul (hf : HasLogJetBound σ f) (hg : HasLogJetBound τ g) :
    HasLogJetBound (σ + τ) (fun t => f t * g t) := by
  obtain ⟨L, hL⟩ := hf.smooth
  obtain ⟨M, hM⟩ := hg.smooth
  have hLf : ContDiffOn ℝ ∞ f (Ioi (max L M)) :=
    hL.mono (Ioi_subset_Ioi (le_max_left _ _))
  have hMg : ContDiffOn ℝ ∞ g (Ioi (max L M)) :=
    hM.mono (Ioi_subset_Ioi (le_max_right _ _))
  refine ⟨⟨max L M, hLf.mul hMg⟩, ?_⟩
  intro k
  choose C hC hb using hf.bound
  choose D hD hd using hg.bound
  let K := ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : R)‖ * C i * D (k - i)
  refine ⟨K, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (hC i)) (hD _)), ?_⟩
  have hfb : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedDeriv i f t‖ ≤ C i * Real.exp (σ * t) :=
    (eventually_all_finset _).mpr (fun i _ => hb i)
  have hgb : ∀ᶠ t in atTop, ∀ i ∈ Finset.range (k + 1),
      ‖iteratedDeriv (k - i) g t‖ ≤ D (k - i) * Real.exp (τ * t) :=
    (eventually_all_finset _).mpr (fun i _ => hd (k - i))
  filter_upwards [hfb, hgb, eventually_gt_atTop (max L M)] with t ht hu htm
  rw [iteratedDeriv_fun_mul
    (((hLf t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (((hMg t htm).contDiffAt (Ioi_mem_nhds htm)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        (‖(k.choose i : R)‖ * C i * D (k - i)) * Real.exp ((σ + τ) * t) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul (ht i hi) (hu i hi) (norm_nonneg _)
        (mul_nonneg (hC _) (Real.exp_pos _).le)
      have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (k.choose i : R))
      apply ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      convert hh using 1
      · ring
      · rw [add_mul, Real.exp_add]
        ring
    _ = K * Real.exp ((σ + τ) * t) := by rw [← Finset.sum_mul]

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Leading high-derivative row of the radial spectral equation

The original logarithmic damping is an exponential diagonal plus a bounded
matrix. Repeated falling-Euler differentiation produces its powers as the
leading velocity coefficient. The remaining coefficient is two powers of
radius smaller; this is an operator statement for both channels together.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

private theorem eulerRows_one (B C : ℝ → End) :
    homogeneousEulerRows B C 1 = (fun _ => 0, fun _ => 1) := by
  apply Prod.ext <;> funext t <;> apply ContinuousLinearMap.ext <;> intro w
  all_goals simp [homogeneousEulerRows, sub_apply, smul_apply]

theorem homogeneousEulerRows_bound (B C : ℝ → End)
    (hB : HasLogJetBound 2 B) (hC : HasLogJetBound 2 C) (n : ℕ) :
    HasLogJetBound (2 * (n : ℝ)) (homogeneousEulerRows B C (n + 1)).1 ∧
      HasLogJetBound (2 * (n : ℝ)) (homogeneousEulerRows B C (n + 1)).2 := by
  induction n with
  | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, eulerRows_one]
      exact ⟨by simpa using (HasLogJetBound.zero 0 :
        HasLogJetBound 0 (fun _ : ℝ => (0 : End))),
        by simpa using (HasLogJetBound.const (1 : End))⟩
  | succ n ih =>
      let S := (homogeneousEulerRows B C (n + 1)).1
      let T := (homogeneousEulerRows B C (n + 1)).2
      have hm : 2 * (n : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast <;> linarith
      have hSC : HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ)) (fun t => T t * C t) := by
        convert ih.2.mul hC using 1
        all_goals try with_reducible_and_instances rfl
        push_cast
        ring
      have hTB : HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ)) (fun t => T t * B t) := by
        convert ih.2.mul hB using 1
        all_goals try with_reducible_and_instances rfl
        push_cast
        ring
      have hS : HasLogJetBound (2 * (n : ℝ)) S := ih.1
      have hT : HasLogJetBound (2 * (n : ℝ)) T := ih.2
      have hs := ((hS.deriv.sub (hS.smul (n + 1))).mono hm).sub hSC
      have ht := (((hS.add hT.deriv).sub (hT.smul (n + 1))).mono hm).sub hTB
      change HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ))
          (fun t => deriv S t - ((n + 1 : ℕ) : ℝ) • S t - T t * C t) ∧
        HasLogJetBound (2 * ((n + 1 : ℕ) : ℝ))
          (fun t => S t + deriv T t - ((n + 1 : ℕ) : ℝ) • T t - T t * B t)
      constructor
      · simpa only [Nat.cast_add, Nat.cast_one] using hs
      · simpa only [Nat.cast_add, Nat.cast_one] using ht

theorem homogeneousEulerLeading_step (D : End) (n : ℕ) (t : ℝ) :
    -(homogeneousEulerLeading D n t * (Real.exp (2 * t) • D)) =
      homogeneousEulerLeading D (n + 1) t := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [homogeneousEulerLeading, neg_apply, smul_apply, mul_apply_eq_comp,
    ContinuousLinearMap.map_smul_of_tower, smul_smul, pow_succ, map_neg]
  rw [← Real.exp_add]
  have he : 2 * (n : ℝ) * t + 2 * t = 2 * ((n + 1 : ℕ) : ℝ) * t := by
    push_cast
    ring
  rw [he]
  simp only [smul_neg]

theorem homogeneousEulerRows_leading (B C : ℝ → End) (D : End) (B₀ : ℝ → End)
    (hB₀ : HasLogJetBound 0 B₀) (hC : HasLogJetBound 2 C)
    (hB : ∀ t, B t = B₀ t + Real.exp (2 * t) • D) (n : ℕ) :
    HasLogJetBound (2 * ((n : ℝ) - 1))
      (fun t => (homogeneousEulerRows B C (n + 1)).2 t - homogeneousEulerLeading D n t) := by
  have hBbound : HasLogJetBound 2 B := by
    have hb := (hB₀.mono (by norm_num : (0 : ℝ) ≤ 2)).add
      (HasLogJetBound.exponential 2 D)
    simpa only [show (fun t => B₀ t + Real.exp (2 * t) • D) = B from funext (fun t => (hB t).symm)] using hb
  induction n with
  | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, eulerRows_one]
      simpa [homogeneousEulerLeading] using
        (HasLogJetBound.zero (-2) : HasLogJetBound (-2) (fun _ : ℝ => (0 : End)))
  | succ n ih =>
      let S := (homogeneousEulerRows B C (n + 1)).1
      let T := (homogeneousEulerRows B C (n + 1)).2
      obtain ⟨hS, hT⟩ := homogeneousEulerRows_bound B C hBbound hC n
      have hrem : HasLogJetBound (2 * (n : ℝ))
          (fun t => (T t - homogeneousEulerLeading D n t) * (Real.exp (2 * t) • D)) := by
        convert ih.mul (HasLogJetBound.exponential 2 D) using 1
        all_goals try with_reducible_and_instances rfl
        ring
      have hlow : HasLogJetBound (2 * (n : ℝ))
          (fun t => S t + deriv T t - (n + 1 : ℝ) • T t - T t * B₀ t) := by
        have hm : HasLogJetBound (2 * (n : ℝ)) (fun t => T t * B₀ t) := by
          simpa only [add_zero] using hT.mul hB₀
        exact ((hS.add hT.deriv).sub (hT.smul (n + 1))).sub hm
      have heq : (fun t => (homogeneousEulerRows B C (n + 1 + 1)).2 t -
          homogeneousEulerLeading D (n + 1) t) =
          (fun t => (S t + deriv T t - (n + 1 : ℝ) • T t - T t * B₀ t) -
            (T t - homogeneousEulerLeading D n t) * (Real.exp (2 * t) • D)) := by
        funext t
        change S t + deriv T t - ((n + 1 : ℕ) : ℝ) • T t - T t * B t -
          homogeneousEulerLeading D (n + 1) t = _
        rw [hB t, ← homogeneousEulerLeading_step D n t]
        push_cast
        rw [mul_add, sub_mul]
        abel
      rw [heq]
      convert hlow.sub hrem using 1
      all_goals try with_reducible_and_instances rfl
      push_cast
      ring

/-- The actual leading diagonal has a positive lower stretch. The operator
error is uniformly smaller, simultaneously for all vectors in both channels. -/
theorem homogeneousEulerRows_norm_lower (B C : ℝ → End) (D : End) (B₀ : ℝ → End)
    (hB₀ : HasLogJetBound 0 B₀) (hC : HasLogJetBound 2 C)
    (hB : ∀ t, B t = B₀ t + Real.exp (2 * t) • D)
    (c : ℝ) (hc : 0 < c) (hD : ∀ w : V, ‖D w‖ = c * ‖w‖) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ w : V,
      (c ^ n / 2) * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
        ‖(homogeneousEulerRows B C (n + 1)).2 t w‖ := by
  have hp (k : ℕ) (w : V) : ‖((-D) ^ k) w‖ = c ^ k * ‖w‖ := by
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, ih]
        simp only [neg_apply, norm_neg, hD, pow_succ]
        ring
  have hlead (t : ℝ) (w : V) :
      ‖homogeneousEulerLeading D n t w‖ = c ^ n * Real.exp (2 * (n : ℝ) * t) * ‖w‖ := by
    simp only [homogeneousEulerLeading, smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hp]
    ring
  obtain ⟨E, hE, hb⟩ := (homogeneousEulerRows_leading B C D B₀ hB₀ hC hB n).bound 0
  have hsmall : ∀ᶠ t : ℝ in atTop, E * Real.exp (-2 * t) ≤ c ^ n / 2 := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)).const_mul E
    have hpos : E * 0 < c ^ n / 2 := by
      rw [mul_zero]
      exact div_pos (pow_pos hc _) (by norm_num)
    have hh' := hh.eventually (gt_mem_nhds hpos)
    simpa only [Function.comp_def, id_eq, neg_mul] using hh'.mono (fun _ h => h.le)
  filter_upwards [hb, hsmall] with t ht hs
  intro w
  simp only [iteratedDeriv_zero] at ht
  let T := (homogeneousEulerRows B C (n + 1)).2 t
  let A := homogeneousEulerLeading D n t
  have herr : ‖(T - A) w‖ ≤ (c ^ n / 2) * Real.exp (2 * (n : ℝ) * t) * ‖w‖ := by
    have he := (ContinuousLinearMap.le_opNorm (T - A) w).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg w))
    apply he.trans
    have heq : Real.exp (2 * ((n : ℝ) - 1) * t) =
        Real.exp (-2 * t) * Real.exp (2 * (n : ℝ) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (Real.exp_pos (2 * (n : ℝ) * t)).le (norm_nonneg w))
    first | (convert hh using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))
  have htri : ‖A w‖ ≤ ‖T w‖ + ‖(T - A) w‖ := by
    calc
      ‖A w‖ = ‖T w - (T - A) w‖ := by simp only [sub_apply, sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  change ‖homogeneousEulerLeading D n t w‖ ≤ _ at htri
  rw [hlead] at htri
  change _ ≤ ‖T w‖
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetOperations
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear maps and polynomial operations on logarithmic jet bounds

These operations apply the checked scalar jet bounds to the two-channel
coefficient matrices of the original radial equation.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

namespace HasLogJetBound

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {σ : ℝ} {f : ℝ → A}

theorem map (hf : HasLogJetBound σ f) (L : A →L[ℝ] B) :
    HasLogJetBound σ (fun t => L (f t)) := by
  obtain ⟨T, hT⟩ := hf.smooth
  refine ⟨⟨T, L.contDiff.comp_contDiffOn hT⟩, ?_⟩
  intro k
  obtain ⟨C, hC, hb⟩ := hf.bound k
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hb, eventually_gt_atTop T] with t ht hTt
  have hs := (hT t hTt).contDiffAt (Ioi_mem_nhds hTt)
  have hh := L.norm_iteratedFDeriv_comp_left hs (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Function.comp_def] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring))

theorem pair {g : ℝ → B} (hf : HasLogJetBound σ f) (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => (f t, g t)) := by
  have hp := (hf.map (ContinuousLinearMap.inl ℝ A B)).add
    (hg.map (ContinuousLinearMap.inr ℝ A B))
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using hp

theorem conj {g : ℝ → ℂ} (hg : HasLogJetBound σ g) :
    HasLogJetBound σ (fun t => star (g t)) := by
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply] using
    hg.map Complex.conjCLE.toContinuousLinearMap

theorem const_mul {g : ℝ → ℂ} (hg : HasLogJetBound σ g) (c : ℂ) :
    HasLogJetBound σ (fun t => c * g t) := by
  simpa only [zero_add] using (HasLogJetBound.const c).mul hg

theorem pow {g : ℝ → ℂ} (hg : HasLogJetBound σ g) (m : ℕ) :
    HasLogJetBound ((m : ℝ) * σ) (fun t => (g t) ^ m) := by
  induction m with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using HasLogJetBound.const (1 : ℂ)
  | succ m ih =>
      have he : ((m + 1 : ℕ) : ℝ) * σ = (m : ℝ) * σ + σ := by push_cast <;> ring
      simpa only [he, pow_succ] using ih.mul hg

theorem twoColumns {u v : ℝ → ℂ × ℂ}
    (hu : HasLogJetBound σ u) (hv : HasLogJetBound σ v) :
    HasLogJetBound σ (fun t => spectralTwoColumns (u t) (v t)) := by
  exact (hu.map ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).restrictScalars ℝ)).add
      (hv.map ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
        (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ))

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual radial coefficients satisfy the finite Euler-row bounds

In logarithmic radius, the normalized profile contributes bounded jets.
The sole growing coefficient is the explicit Schrödinger diagonal.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousLogFastDiagonal_norm (w : V) :
    ‖homogeneousLogFastDiagonal w‖ = (1 / 2 : ℝ) * ‖w‖ := by
  simp only [homogeneousLogFastDiagonal, spectralTwoColumns_apply, Prod.norm_def,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, zero_add, norm_mul, norm_div, norm_neg,
    Complex.norm_I, Complex.norm_ofNat]
  rw [← max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm]

theorem HasLogJetBound.spectralDiagonal {σ : ℝ} {q : ℝ → ℂ}
    (hq : HasLogJetBound σ q) (m : ℕ) :
    HasLogJetBound (2 * (m : ℝ) * σ) (fun t => spectralDiagonalCoefficient m (q t)) := by
  have hp := ((hq.pow m).mul (hq.conj.pow m)).const_mul (m + 1)
  have he : (m : ℝ) * σ + (m : ℝ) * σ = 2 * (m : ℝ) * σ := by ring
  simpa only [spectralDiagonalCoefficient, he, Nat.cast_add, Nat.cast_one, mul_assoc] using hp

theorem HasLogJetBound.spectralCross {σ : ℝ} {q : ℝ → ℂ}
    (hq : HasLogJetBound σ q) (m : ℕ) (hm : 1 ≤ m) :
    HasLogJetBound (2 * (m : ℝ) * σ) (fun t => spectralCrossCoefficient m (q t)) := by
  have hp := ((hq.pow (m + 1)).mul (hq.conj.pow (m - 1))).const_mul m
  have he : ((m + 1 : ℕ) : ℝ) * σ + ((m - 1 : ℕ) : ℝ) * σ = 2 * (m : ℝ) * σ := by
    rw [Nat.cast_add, Nat.cast_sub hm]
    push_cast
    ring
  simpa only [spectralCrossCoefficient, he, mul_assoc] using hp

theorem homogeneousLogRadialStiffness_bound (νp νm eta : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (σ : ℝ) (hσ : 2 * (m : ℝ) * σ = -2)
    (Q : ℝ → ℂ) (hQ : HasLogJetBound σ Q) :
    HasLogJetBound 2 (homogeneousLogRadialStiffness νp νm eta m Q) := by
  have hD : HasLogJetBound (-2) (fun t => spectralDiagonalCoefficient m (Q t)) := by
    simpa only [hσ] using hQ.spectralDiagonal m
  have hC : HasLogJetBound (-2) (fun t => spectralCrossCoefficient m (Q t)) := by
    simpa only [hσ] using hQ.spectralCross m hm
  let F : ℝ → End := fun t => spectralTwoColumns
    (-spectralDiagonalCoefficient m (Q t), -star (spectralCrossCoefficient m (Q t)))
    (-spectralCrossCoefficient m (Q t), -star (spectralDiagonalCoefficient m (Q t)))
  have hF : HasLogJetBound (-2) F :=
    (hD.neg.pair hC.conj.neg).twoColumns (hC.neg.pair hD.conj.neg)
  have hsmall : HasLogJetBound 0 (fun t => Real.exp (2 * t) • F t) := by
    have hp := (HasLogJetBound.exponential 2 (1 : End)).mul hF
    have he : (fun t => (Real.exp (2 * t) • (1 : End)) * F t) =
        (fun t => Real.exp (2 * t) • F t) := by
      funext t
      rfl
    simpa only [he, show (2 : ℝ) + -2 = 0 by norm_num] using hp
  exact ((HasLogJetBound.exponential 2
    (spectralTwoColumns (-Complex.I * νp / 2, 0) (0, Complex.I * νm / 2))).add
      ((HasLogJetBound.const (spectralTwoColumns (-eta, 0) (0, -eta))).mono
        (by norm_num : (0 : ℝ) ≤ 2))).add (hsmall.mono (by norm_num : (0 : ℝ) ≤ 2))

theorem radialExteriorCanonical_logJetBound (ν b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (hb : b ≠ 0) :
    HasLogJetBound 0 (fun t => (radialExteriorCanonical ν m b L t).1) := by
  refine ⟨⟨L, radialExteriorODE_position_contDiffOn ν m _ L
    (fun t ht => ((radialExteriorCanonical_spec hX).2.2 t ht.le).2)⟩, ?_⟩
  intro k
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    radialExteriorCanonical_derivatives_bounded ν b m L hX hb k

theorem homogeneousPhysicalProfile_logJetBound (ν : ℂ) (q : ℝ → ℂ)
    (hq : HasLogJetBound 0 q) :
    HasLogJetBound ν.re (fun t => Complex.exp (ν * (t : ℂ)) * q t) := by
  obtain ⟨L, hL⟩ := hq.smooth
  refine ⟨⟨L, (radial_complexExp_contDiff ν).contDiffOn.mul hL⟩, ?_⟩
  apply radial_logarithmic_product_bound ν q L hL
  intro k
  simpa only [zero_mul, Real.exp_zero, mul_one] using hq.bound k

theorem homogeneousCanonicalEulerRows_norm_lower (ν νp νm eta b : ℂ)
    (m n : ℕ) (hm : 1 ≤ m) (hν : 2 * (m : ℝ) * ν.re = -2)
    (L : ℝ) (hX : HasRadialExterior ν m b L) (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ w : V,
      ((1 / 2 : ℝ) ^ n / 2) * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
        ‖(homogeneousEulerRows homogeneousLogRadialDamping
          (homogeneousLogRadialStiffness νp νm eta m
            (fun s => Complex.exp (ν * (s : ℂ)) *
              (radialExteriorCanonical ν m b L s).1)) (n + 1)).2 t w‖ := by
  exact homogeneousEulerRows_norm_lower _ _ homogeneousLogFastDiagonal
    (fun _ => (10 : End)) (HasLogJetBound.const _)
    (homogeneousLogRadialStiffness_bound νp νm eta m hm ν.re hν _
      (homogeneousPhysicalProfile_logJetBound ν _
        (radialExteriorCanonical_logJetBound ν b m L hX hb)))
    (fun _ => rfl) (1 / 2) (by norm_num) homogeneousLogFastDiagonal_norm n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

namespace HomogeneousSpectralExpr

theorem eval_pow (F : ℝ → Fin 6 → ℂ) (t : ℝ) (a : HomogeneousSpectralExpr) (n : ℕ) :
    eval F t (pow a n) = eval F t a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, eval, ih, pow_succ]

theorem hasDerivAt_eval (D : Fin 6 → HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (t : ℝ)
    (hF : ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (a : HomogeneousSpectralExpr) :
    HasDerivAt (fun s => eval F s a) (eval F t (differentiate D a)) t := by
  induction a with
  | constant c => exact hasDerivAt_const t c
  | exponential =>
      convert (((hasDerivAt_id t).const_mul 2).exp).ofReal_comp using 1 <;>
        simp only [eval, differentiate, Complex.ofReal_mul, Complex.ofReal_ofNat, id_eq, mul_one]
      ring
  | coordinate i => exact hF i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | conjugate a ha => exact ha.star

theorem iteratedDeriv_eval (D : Fin 6 → HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (L : ℝ)
    (hF : ∀ t, L < t → ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (a : HomogeneousSpectralExpr) (k : ℕ) : ∀ t, L < t →
      iteratedDeriv k (fun s => eval F s a) t = eval F t ((differentiate D)^[k] a) := by
  induction k with
  | zero => intro t ht; rfl
  | succ k ih =>
      intro t ht
      have he : iteratedDeriv k (fun s => eval F s a) =ᶠ[𝓝 t]
          (fun s => eval F s ((differentiate D)^[k] a)) := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        exact ih s hs
      rw [iteratedDeriv_succ, he.deriv_eq]
      simpa only [Function.iterate_succ_apply'] using
        (hasDerivAt_eval D F t (hF t ht) ((differentiate D)^[k] a)).deriv

theorem eval_exponential_bound (a : HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (M U : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t, U ≤ t → ∀ i, ‖F t i‖ ≤ M) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ t, U ≤ t → 0 ≤ t →
      ‖eval F t a‖ ≤ B * Real.exp (C * t) := by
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
  | coordinate i =>
      refine ⟨0, M, le_rfl, hM, ?_⟩
      intro t ht ht0
      simpa only [eval, zero_mul, Real.exp_zero, mul_one] using hF t ht i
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
        ‖eval F t (add a b)‖ ≤ ‖eval F t a‖ + ‖eval F t b‖ := norm_add_le _ _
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
        ‖eval F t (mul a b)‖ = ‖eval F t a‖ * ‖eval F t b‖ := norm_mul _ _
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

theorem derivatives_exponential_bound (D : Fin 6 → HomogeneousSpectralExpr)
    (F : ℝ → Fin 6 → ℂ) (L U M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ t, L < t → ∀ i, HasDerivAt (fun s => F s i) (eval F t (D i)) t)
    (hB : ∀ t, U ≤ t → ∀ i, ‖F t i‖ ≤ M) (i : Fin 6) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => F s i) t‖ ≤ B * Real.exp (C * t) := by
  obtain ⟨C, B, hC, hB0, hb⟩ := eval_exponential_bound
    ((differentiate D)^[k] (coordinate i)) F M U hM hB
  let T := max U (max 0 (L + 1))
  have hLT : L < T := lt_of_lt_of_le (by linarith : L < L + 1)
    ((le_max_right 0 _).trans (le_max_right U _))
  refine ⟨C, B, T, hC, hB0, hLT, ?_⟩
  intro t ht
  rw [show iteratedDeriv k (fun s => F s i) t =
      eval F t ((differentiate D)^[k] (coordinate i)) from
    iteratedDeriv_eval D F L hF (coordinate i) k t (hLT.trans_le ht)]
  exact hb t ((le_max_left U _).trans ht)
    (((le_max_left 0 _).trans (le_max_right U _)).trans ht)

end HomogeneousSpectralExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowthEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Applying polynomial derivative growth to the actual circular equation -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneousSpectralDifferential_eval (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ) (i : Fin 6) :
    HomogeneousSpectralExpr.eval (homogeneousSpectralState q Y) t
      (homogeneousSpectralDifferential ν νp νm eta m i) =
      homogeneousSpectralState
        (fun _ => radialExteriorODEField ν m t (q t))
        (fun _ => circularLeadingField t (Y t) +
          circularBoundedField νp νm eta m (q t).1 (Y t)) t i := by
  fin_cases i <;>
    simp only [homogeneousSpectralDifferential, HomogeneousSpectralExpr.eval,
      HomogeneousSpectralExpr.eval_pow, homogeneousSpectralState_zero,
      homogeneousSpectralState_one, homogeneousSpectralState_two, homogeneousSpectralState_three,
      homogeneousSpectralState_four, homogeneousSpectralState_five,
      Matrix.cons_val_zero', Matrix.cons_val_succ',
      radialExteriorODEField, circularLeadingField, circularBoundedField,
      spectralDiagonalCoefficient, spectralCrossCoefficient, oddPowerNonlinearity,
      Complex.ofReal_div, Complex.ofReal_ofNat,
      star_add, star_mul, star_natCast, star_one, Nat.cast_add, Nat.cast_one]
  all_goals simp only [homogeneousSpectralState, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Prod.fst_add, Prod.snd_add]
  all_goals ring

theorem homogeneousSpectralState_hasDerivAt (ν νp νm eta : ℂ) (m : ℕ)
    (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t : ℝ)
    (hq : HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t) (i : Fin 6) :
    HasDerivAt (fun s => homogeneousSpectralState q Y s i)
      (HomogeneousSpectralExpr.eval (homogeneousSpectralState q Y) t
        (homogeneousSpectralDifferential ν νp νm eta m i)) t := by
  rw [homogeneousSpectralDifferential_eval]
  have hq₀ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have hq₁ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hn := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  fin_cases i
  · exact hq₀
  · exact hq₁
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  · exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hn
  · exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hn

theorem homogeneousSpectralState_bound (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (t M : ℝ)
    (hq : ‖q t‖ ≤ M) (hY : ‖Y t‖ ≤ M) (i : Fin 6) :
    ‖homogeneousSpectralState q Y t i‖ ≤ M := by
  fin_cases i
  · exact (norm_fst_le _).trans hq
  · exact (norm_snd_le _).trans hq
  · exact (norm_fst_le _).trans ((norm_fst_le _).trans hY)
  · exact (norm_snd_le _).trans ((norm_fst_le _).trans hY)
  · exact (norm_fst_le _).trans ((norm_snd_le _).trans hY)
  · exact (norm_snd_le _).trans ((norm_snd_le _).trans hY)

theorem homogeneousSpectral_derivatives_exponential_bound
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄)
    (L U M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hbq : ∀ t, U ≤ t → ‖q t‖ ≤ M) (hbY : ∀ t, U ≤ t → ‖Y t‖ ≤ M)
    (i : Fin 6) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => homogeneousSpectralState q Y s i) t‖ ≤
        B * Real.exp (C * t) := by
  exact HomogeneousSpectralExpr.derivatives_exponential_bound
    (homogeneousSpectralDifferential ν νp νm eta m) (homogeneousSpectralState q Y) L U M hM
    (fun t ht => homogeneousSpectralState_hasDerivAt ν νp νm eta m q Y t
      (hq t ht) (hY t ht))
    (fun t ht i => homogeneousSpectralState_bound q Y t M (hbq t ht) (hbY t ht) i) i k

theorem homogeneousCoupledSpectralField_contDiff (ν νp νm eta : ℂ) (m : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (homogeneousCoupledSpectralField ν νp νm eta m)) := by
  have he : ContDiff ℝ ∞ (fun z : ℝ × ((ℂ × ℂ) × V₄) =>
      ((Real.exp (2 * z.1) / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).div_const 2)
  have hstar : ContDiff ℝ ∞ (star : ℂ → ℂ) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
  unfold Function.uncurry homogeneousCoupledSpectralField radialExteriorODEField
    circularLeadingField circularBoundedField spectralDiagonalCoefficient
    spectralCrossCoefficient oddPowerNonlinearity
  fun_prop

theorem homogeneousSpectral_solution_contDiffOn
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄) (L : ℝ)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t) :
    ContDiffOn ℝ ∞ Y (Ioi L) := by
  have hZ : ContDiffOn ℝ ∞ (fun t => (q t, Y t)) (Ioi L) := by
    intro r hr
    change L < r at hr
    have hI : Icc ((r + L) / 2) (r + 1) ⊆ Ioi L := fun t ht => by
      change L < t
      linarith [ht.1]
    have hF := (homogeneousCoupledSpectralField_contDiff ν νp νm eta m).contDiffOn
      (s := Icc ((r + L) / 2) (r + 1) ×ˢ (univ : Set ((ℂ × ℂ) × V₄)))
    have hh := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hF
      (fun t ht => ((hq t (hI ht)).prodMk (hY t (hI ht))).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
    exact (hh r ⟨by linarith, by linarith⟩).contDiffAt
      (Icc_mem_nhds (by linarith) (by linarith)) |>.contDiffWithinAt
  exact hZ.snd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiating arbitrary-order outgoing value expansions

Only the already constructed value expansions and coarse ODE derivative
growth are used. In particular no differentiated asymptotic is assumed.
-/

open Polynomial Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

theorem radialPolynomial_positive_derivative_decay (P : ℂ[X]) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t →
      ‖iteratedDeriv k (radialExteriorPolynomialFunction P) t‖ ≤ B * Real.exp (-2 * t) := by
  have hX : X ∣ P - C (P.coeff 0) := by
    apply X_dvd_iff.mpr
    simp
  obtain ⟨B, hB, hb⟩ := radialExteriorPolynomial_deriv_decay (P - C (P.coeff 0)) 1 k (by simpa using hX)
  refine ⟨B, hB, ?_⟩
  intro t ht
  have he : radialExteriorPolynomialFunction (P - C (P.coeff 0)) =
      radialExteriorPolynomialFunction P - fun _ => P.coeff 0 := by
    funext s
    simp only [radialExteriorPolynomialFunction, eval_sub, eval_C, Pi.sub_apply]
  have h := hb t ht
  rw [he, iteratedDeriv_sub ((radialPolynomialFunction_contDiff P).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    contDiffAt_const, iteratedDeriv_const] at h
  simpa only [Nat.ne_of_gt hk, ite_false, if_false, sub_zero, Nat.cast_one, mul_one] using h

theorem radial_arbitrary_approximation_positive_derivative_decay
    (F : ℝ → ℂ) (P : ℕ → ℂ[X]) (L : ℝ)
    (hF : ContDiffOn ℝ ∞ F (Ioi L))
    (hgrowth : ∀ k : ℕ, ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ t, T ≤ t → ‖iteratedDeriv k F t‖ ≤ B * Real.exp (C * t))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖F t - radialExteriorPolynomialFunction (P j) t‖ ≤
        A * Real.exp (-(2 * (j : ℝ)) * t)) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k F t‖ ≤ A * Real.exp (-2 * t) := by
  obtain ⟨j, _hj, A, T, hA, hb⟩ :=
    radial_expansion_derivative_selection F P L hF hgrowth happrox k 2 (by norm_num) 0
  obtain ⟨B, hB, hp⟩ := radialPolynomial_positive_derivative_decay (P j) k hk
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ),
    eventually_gt_atTop L] with t ht ht0 hLt
  have hf : ContDiffAt ℝ k F t :=
    ((hF t hLt).contDiffAt (Ioi_mem_nhds hLt)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have h := hb t ht
  rw [iteratedDeriv_sub hf ((radialPolynomialFunction_contDiff (P j)).contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))] at h
  calc
    ‖iteratedDeriv k F t‖ =
        ‖(iteratedDeriv k F t - iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t) +
          iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t‖ := by rw [sub_add_cancel]
    _ ≤
        ‖iteratedDeriv k F t - iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t‖ +
          ‖iteratedDeriv k (radialExteriorPolynomialFunction (P j)) t‖ :=
      norm_add_le _ _
    _ ≤ A * Real.exp (-2 * t) + B * Real.exp (-2 * t) := add_le_add h (hp t ht0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted correction for the actual coupled circular coefficient field. -/

namespace DefocusingNLS

theorem exists_circular_correction (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ : ℝ) (q : ℝ → ℂ) (hq : Continuous q) (hqM : ∀ t, ‖q t‖ ≤ M)
    (hκ : circularFieldBound νp νm η m M < κ) (r : CircularTailSpace) :
    ∃ v : CircularTailSpace,
      ‖v‖ ≤ ‖r‖/(κ-circularFieldBound νp νm η m M) ∧
      ∀ t, HasDerivAt (circularTailEvaluation v)
        (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
          circularBoundedField νp νm η m (q t) (circularTailEvaluation v t)+
          circularTailEvaluation r t) t := by
  let L := circularFieldBound νp νm η m M
  let N := fun t z => circularBoundedField νp νm η m (q t) z+circularTailEvaluation r t
  have hL : 0 ≤ L := circularFieldBound_nonneg νp νm η m M
  have hκ0 : 0 < κ := lt_of_le_of_lt hL hκ
  have hN : Continuous (Function.uncurry N) := by
    exact ((circularBoundedField_continuous νp νm η m).comp
      ((hq.comp continuous_fst).prodMk continuous_snd)).add
      ((circularTailEvaluation_continuous r).comp continuous_fst)
  have hN0 : ∀ t, ‖N t 0‖ ≤ ‖r‖ := by
    intro t
    dsimp [N]
    rw [circularBoundedField_zero,zero_add]
    exact circularTailEvaluation_norm r t
  have hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖ := by
    intro t z w
    simpa only [N,add_sub_add_right_eq_sub] using
      circularBoundedField_difference νp νm η m hm M (q t) (hqM t) z w
  obtain ⟨v,hv,_,hd⟩ := exists_circular_weighted_ODE κ L ‖r‖ hκ0 hL hκ (norm_nonneg r)
    N hN hN0 hLip
  refine ⟨v,hv,?_⟩
  intro t
  simpa only [N,add_assoc] using hd t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUnweight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the coupled spectral correction. -/

open Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularUnweight_hasDerivAt (κ t : ℝ) (νp νm η : ℂ) (m : ℕ)
    (q : ℂ) (v : CircularTailSpace) (R : E₄)
    (hv : HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField νp νm η m q (circularTailEvaluation v t)+R) t) :
    HasDerivAt (circularUnweight κ v)
      (circularLeadingField t (circularUnweight κ v t)+
        circularBoundedField νp νm η m q (circularUnweight κ v t)+Real.exp (-κ*t) • R) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-κ*s)) (-κ*Real.exp (-κ*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-κ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
  apply (he.smul hv).congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularUnweight,circularLeadingField,circularBoundedField,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
  all_goals push_cast; ring

theorem circularUnweight_norm (κ t : ℝ) (v : CircularTailSpace) :
    ‖circularUnweight κ v t‖ ≤ Real.exp (-κ*t)*‖v‖ := by
  rw [circularUnweight,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (circularTailEvaluation_norm v t) (Real.exp_nonneg _)

theorem circularUnweight_tendsto (κ : ℝ) (hκ : 0 < κ) (v : CircularTailSpace) :
    Tendsto (circularUnweight κ v) atTop (nhds 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-κ*t)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  apply squeeze_zero_norm (fun t => circularUnweight_norm κ t v)
  simpa only [zero_mul] using he.mul_const ‖v‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial approximate solutions of the full two-channel spectral equation. -/

open Polynomial Filter
namespace DefocusingNLS

theorem circularPolynomialJet_hasDerivAt (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (t : ℝ) :
    HasDerivAt (circularPolynomialJet U)
      (circularLeadingField t (circularPolynomialJet U t)+
        circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
          (circularPolynomialJet U t)+circularPolynomialResidualJet νp νm η m P U t) t := by
  have hp := spectralPolynomialResidual_equation 1 νp η
    (spectralDiagonalPolynomial m P) (spectralCrossPolynomial m P) U.1 U.2 t
  have hm := spectralPolynomialResidual_equation (-1) νm η
    (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
    (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) U.2 U.1 t
  have hs (Q : ℂ[X]) :
      radialExteriorPolynomialFunction (Polynomial.mapRingHom (starRingEnd ℂ) Q) t=
        star (radialExteriorPolynomialFunction Q t) := by
    simpa only [radialExteriorPolynomialFunction,Polynomial.coe_mapRingHom,
      Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := Q) (starRingEnd ℂ) (Real.exp (-2*t) : ℂ))
  have hA : radialExteriorPolynomialFunction (spectralDiagonalPolynomial m P) t=
      spectralDiagonalCoefficient m (radialExteriorPolynomialFunction P t) :=
    spectralDiagonalPolynomial_eval m P (Real.exp (-2*t))
  have hB : radialExteriorPolynomialFunction (spectralCrossPolynomial m P) t=
      spectralCrossCoefficient m (radialExteriorPolynomialFunction P t) :=
    spectralCrossPolynomial_eval m P (Real.exp (-2*t))
  rw [hs,hs,hA,hB] at hm
  rw [hA,hB] at hp
  apply (((radialExteriorPolynomialFunction_hasDerivAt U.1 t).prodMk
    (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler U.1) t)).prodMk
    ((radialExteriorPolynomialFunction_hasDerivAt U.2 t).prodMk
      (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler U.2) t))).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet]
  · simp only [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet,Prod.fst_add,Prod.snd_add,
      spectralPolynomialResidualPair]
    linear_combination hp
  · simp [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet]
  · simp only [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet,Prod.snd_add,
      spectralPolynomialResidualPair]
    linear_combination hm

theorem circularPolynomialJet_tendsto (U : ℂ[X] × ℂ[X]) :
    Tendsto (circularPolynomialJet U) atTop
      (nhds ((U.1.coeff 0,0),(U.2.coeff 0,0))) := by
  have hzero (P : ℂ[X]) : (radialPolynomialEuler P).coeff 0=0 := by
    simp [radialPolynomialEuler_coeff]
  unfold circularPolynomialJet
  simpa only [hzero] using
    ((radialExteriorPolynomialFunction_tendsto U.1).prodMk_nhds
      (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler U.1))).prodMk_nhds
      ((radialExteriorPolynomialFunction_tendsto U.2).prodMk_nhds
        (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler U.2)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Adding a decaying correction to a polynomial spectral column. -/

open Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPolynomial_corrected (νp νm η : ℂ) (m : ℕ) (P : ℂ[X])
    (U : ℂ[X] × ℂ[X]) (Y : ℝ → E₄) (q : ℂ) (t : ℝ)
    (hY : HasDerivAt Y
      (circularLeadingField t (Y t)+circularBoundedField νp νm η m q (Y t)+
        (circularBoundedField νp νm η m q (circularPolynomialJet U t)-
         circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
           (circularPolynomialJet U t))-
        circularPolynomialResidualJet νp νm η m P U t) t) :
    HasDerivAt (fun s => circularPolynomialJet U s+Y s)
      (circularLeadingField t (circularPolynomialJet U t+Y t)+
        circularBoundedField νp νm η m q (circularPolynomialJet U t+Y t)) t := by
  apply ((circularPolynomialJet_hasDerivAt νp νm η m P U t).add hY).congr_deriv
  rw [circularLeadingField_add,circularBoundedField_add]
  abel

theorem exists_circularPolynomial_solution (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (M κ T : ℝ) (q : ℝ → ℂ)
    (hq : Continuous q) (hqM : ∀ t, ‖q t‖ ≤ M)
    (hκ : circularFieldBound νp νm η m M < κ) (r : CircularTailSpace)
    (hr : ∀ t, T ≤ t → Real.exp (-κ*t) • circularTailEvaluation r t=
      (circularBoundedField νp νm η m (q t) (circularPolynomialJet U t)-
       circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
         (circularPolynomialJet U t))-
        circularPolynomialResidualJet νp νm η m P U t) :
    ∃ v : CircularTailSpace,
      ‖v‖ ≤ ‖r‖/(κ-circularFieldBound νp νm η m M) ∧
      ∀ t, T ≤ t →
      HasDerivAt (fun s => circularPolynomialJet U s+circularUnweight κ v s)
        (circularLeadingField t (circularPolynomialJet U t+circularUnweight κ v t)+
          circularBoundedField νp νm η m (q t)
            (circularPolynomialJet U t+circularUnweight κ v t)) t := by
  obtain ⟨v,hv,hd⟩ := exists_circular_correction νp νm η m hm M κ q hq hqM hκ r
  refine ⟨v,hv,?_⟩
  intro t ht
  apply circularPolynomial_corrected νp νm η m P U (circularUnweight κ v) (q t) t
  simpa only [hr t ht,add_sub_assoc] using
    circularUnweight_hasDerivAt κ t νp νm η m (q t) v (circularTailEvaluation r t) (hd t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The unitary circular gauge and uniqueness of a sufficiently rapidly decaying tail. -/

open Set
namespace DefocusingNLS
local notation "E₂" => ℂ × ℂ
local notation "E₄" => E₂ × E₂

theorem circularGauge_norm (t : ℝ) (z : E₄) : ‖circularGauge t z‖=‖z‖ := by
  simp only [circularGauge,Prod.norm_def,norm_mul,norm_star,radialExteriorPhase_norm,one_mul]

theorem circularGauge_hasDerivAt (Z : ℝ → E₄) (t : ℝ) (F : E₄)
    (hZ : HasDerivAt Z (circularLeadingField t (Z t)+F) t) :
    HasDerivAt (fun s => circularGauge s (Z s)) (circularGauge t F) t := by
  have hZp := (ContinuousLinearMap.fst ℝ E₂ E₂).hasFDerivAt.comp_hasDerivAt t hZ
  have hZm := (ContinuousLinearMap.snd ℝ E₂ E₂).hasFDerivAt.comp_hasDerivAt t hZ
  have hZp0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZp
  have hZp1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZp
  have hZm0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZm
  have hZm1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZm
  change HasDerivAt (fun s => (Z s).1.1) (0+F.1.1) t at hZp0
  change HasDerivAt (fun s => (Z s).1.2)
    (-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).1.2+F.1.2) t at hZp1
  change HasDerivAt (fun s => (Z s).2.1) (0+F.2.1) t at hZm0
  change HasDerivAt (fun s => (Z s).2.2)
    (Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2.2+F.2.2) t at hZm1
  have hp := radialExteriorPhase_second_hasDerivAt 0 t
  have hm : HasDerivAt (fun s => star (radialExteriorPhase 0 s))
      (-Complex.I*(Real.exp (2*t)/2 : ℝ)*star (radialExteriorPhase 0 t)) t := by
    apply hp.star.congr_deriv
    simp only [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    ring
  apply ((hZp0.prodMk (hp.mul hZp1)).prodMk (hZm0.prodMk (hm.mul hZm1))).congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularGauge]
  all_goals ring

theorem circularLeadingField_sub (t : ℝ) (z w : E₄) :
    circularLeadingField t (z-w)=circularLeadingField t z-circularLeadingField t w := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [circularLeadingField,mul_sub]

theorem circular_fast_decay_zero (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ C T : ℝ) (q : ℝ → ℂ) (Z : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η m (q t) (Z t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t‖ ≤ C*Real.exp (-κ*t))
    (hκ : circularFieldBound νp νm η m M < κ) (t : ℝ) (ht : T ≤ t) : Z t=0 := by
  let W := fun s => circularGauge s (Z s)
  let W' := fun s => circularGauge s (circularBoundedField νp νm η m (q s) (Z s))
  have hd : ∀ s, T ≤ s → HasDerivAt W (W' s) s := by
    intro s hs
    exact circularGauge_hasDerivAt Z s _ (hZ s hs)
  have hb : ∀ s, T ≤ s → ‖W' s‖ ≤ circularFieldBound νp νm η m M*‖W s‖ := by
    intro s hs
    simpa only [W,W',circularGauge_norm] using
      circularBoundedField_norm νp νm η m hm M (q s) (hq s hs) (Z s)
  have he := eq_zero_of_fast_exponential_decay W W' (circularFieldBound νp νm η m M)
    κ C T (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hd hb
    (fun s hs => by simpa only [W,circularGauge_norm] using hdec s hs) hκ t ht
  apply norm_eq_zero.mp
  rw [← circularGauge_norm t (Z t)]
  exact norm_eq_zero.mpr he

theorem circular_fast_decay_unique (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ C T : ℝ) (q : ℝ → ℂ) (Z W : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η m (q t) (Z t)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      (circularLeadingField t (W t)+circularBoundedField νp νm η m (q t) (W t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t-W t‖ ≤ C*Real.exp (-κ*t))
    (hκ : circularFieldBound νp νm η m M < κ) (t : ℝ) (ht : T ≤ t) : Z t=W t := by
  apply sub_eq_zero.mp
  apply circular_fast_decay_zero νp νm η m hm M κ C T q (fun s => Z s-W s) hq _ hdec hκ t ht
  intro s hs
  apply ((hZ s hs).sub (hW s hs)).congr_deriv
  rw [circularLeadingField_sub,circularBoundedField_sub]
  abel


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialStability
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite spectral coefficients depend only on the matching finite profile jet. -/

open Polynomial
namespace DefocusingNLS

private theorem polynomial_mul_difference_dvd (D A B C E : ℂ[X])
    (hAB : D ∣ A-B) (hCE : D ∣ C-E) : D ∣ A*C-B*E := by
  have h := dvd_add (dvd_mul_of_dvd_left hAB C) (dvd_mul_of_dvd_right hCE B)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem spectralPolynomial_star_difference_dvd (P Q : ℂ[X]) (j : ℕ)
    (h : X^j ∣ P-Q) :
    X^j ∣ Polynomial.mapRingHom (starRingEnd ℂ) P-
      Polynomial.mapRingHom (starRingEnd ℂ) Q := by
  have hm := Polynomial.map_dvd (starRingEnd ℂ) h
  simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_mapRingHom] using hm

theorem spectralPolynomial_coefficients_difference_dvd (m : ℕ) (P Q : ℂ[X]) (j : ℕ)
    (h : X^j ∣ P-Q) :
    X^j ∣ spectralDiagonalPolynomial m P-spectralDiagonalPolynomial m Q ∧
    X^j ∣ spectralCrossPolynomial m P-spectralCrossPolynomial m Q := by
  have hp (k : ℕ) : X^j ∣ P^k-Q^k := h.trans (sub_dvd_pow_sub_pow P Q k)
  have hs := spectralPolynomial_star_difference_dvd P Q j h
  have hsp (k : ℕ) : X^j ∣
      (Polynomial.mapRingHom (starRingEnd ℂ) P)^k-
      (Polynomial.mapRingHom (starRingEnd ℂ) Q)^k :=
    hs.trans (sub_dvd_pow_sub_pow _ _ k)
  constructor
  · unfold spectralDiagonalPolynomial
    rw [mul_assoc,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right (polynomial_mul_difference_dvd _ _ _ _ _ (hp m) (hsp m)) _
  · unfold spectralCrossPolynomial
    rw [mul_assoc,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right
      (polynomial_mul_difference_dvd _ _ _ _ _ (hp (m+1)) (hsp (m-1))) _

theorem spectralPolynomialResidual_coefficient_change (h ν η : ℂ)
    (A B A' B' U V : ℂ[X]) (j k : ℕ) (hkj : k < j)
    (hA : X^j ∣ A'-A) (hB : X^j ∣ B'-B) :
    (spectralPolynomialResidual h ν η A' B' U V).coeff k=
      (spectralPolynomialResidual h ν η A B U V).coeff k := by
  have hAU := (X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hA U)) k hkj
  have hBV := (X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hB V)) k hkj
  have heA : (A'*U).coeff k=(A*U).coeff k := by
    rw [sub_mul,coeff_sub] at hAU
    exact sub_eq_zero.mp hAU
  have heB : (B'*V).coeff k=(B*V).coeff k := by
    rw [sub_mul,coeff_sub] at hBV
    exact sub_eq_zero.mp hBV
  simp only [spectralPolynomialResidual,coeff_sub,heA,heB]

theorem spectralOutgoingPolynomial_coeff_stable (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j k : ℕ) (hk : k ≤ j) :
    (spectralOutgoingPolynomial νp νm η m P c (j+1)).1.coeff k=
      (spectralOutgoingPolynomial νp νm η m P c j).1.coeff k ∧
    (spectralOutgoingPolynomial νp νm η m P c (j+1)).2.coeff k=
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff k := by
  have hne : j+1 ≠ k := by omega
  simp [spectralOutgoingPolynomial,coeff_monomial,hne]

theorem spectralOutgoingPolynomial_profile_jet (νp νm η : ℂ) (m : ℕ)
    (P Q : ℂ[X]) (c : ℂ × ℂ) (J i : ℕ) (hi : i ≤ J)
    (hPQ : X^J ∣ P-Q) :
    spectralOutgoingPolynomial νp νm η m P c i=
      spectralOutgoingPolynomial νp νm η m Q c i := by
  obtain ⟨hA,hB⟩ := spectralPolynomial_coefficients_difference_dvd m P Q J hPQ
  have hsA := spectralPolynomial_star_difference_dvd
    (spectralDiagonalPolynomial m P) (spectralDiagonalPolynomial m Q) J hA
  have hsB := spectralPolynomial_star_difference_dvd
    (spectralCrossPolynomial m P) (spectralCrossPolynomial m Q) J hB
  induction i with
  | zero => rfl
  | succ i ih =>
    have hiJ : i < J := by omega
    have he := ih (by omega)
    let U := spectralOutgoingPolynomial νp νm η m Q c i
    have hp : (spectralPolynomialResidualPair νp νm η m P U).1.coeff i=
        (spectralPolynomialResidualPair νp νm η m Q U).1.coeff i :=
      spectralPolynomialResidual_coefficient_change 1 νp η _ _ _ _ U.1 U.2 J i hiJ hA hB
    have hm : (spectralPolynomialResidualPair νp νm η m P U).2.coeff i=
        (spectralPolynomialResidualPair νp νm η m Q U).2.coeff i :=
      spectralPolynomialResidual_coefficient_change (-1) νm η _ _ _ _ U.2 U.1 J i hiJ hsA hsB
    simp only [spectralOutgoingPolynomial,he]
    change (U.1+_,U.2+_)=(U.1+_,U.2+_)
    rw [hp,hm]

theorem spectralOutgoingPolynomial_coeff_initial (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j k i : ℕ) (hjk : j ≤ k) (hi : i ≤ j) :
    (spectralOutgoingPolynomial νp νm η m P c k).1.coeff i=
      (spectralOutgoingPolynomial νp νm η m P c j).1.coeff i ∧
    (spectralOutgoingPolynomial νp νm η m P c k).2.coeff i=
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff i := by
  induction k with
  | zero =>
    have hj : j=0 := by omega
    subst j
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    by_cases hj : j=k+1
    · subst j; exact ⟨rfl,rfl⟩
    · have hjk' : j ≤ k := by omega
      have hs := spectralOutgoingPolynomial_coeff_stable νp νm η m P c k i (hi.trans hjk')
      have hh := ih hjk'
      exact ⟨hs.1.trans hh.1,hs.2.trans hh.2⟩

theorem spectralOutgoingPolynomial_order_difference (νp νm η : ℂ) (m : ℕ)
    (P Q : ℂ[X]) (c : ℂ × ℂ) (j k : ℕ) (hjk : j ≤ k)
    (hPQ : X^j ∣ P-Q) :
    X^(j+1) ∣ (spectralOutgoingPolynomial νp νm η m Q c k).1-
      (spectralOutgoingPolynomial νp νm η m P c j).1 ∧
    X^(j+1) ∣ (spectralOutgoingPolynomial νp νm η m Q c k).2-
      (spectralOutgoingPolynomial νp νm η m P c j).2 := by
  have he := spectralOutgoingPolynomial_profile_jet νp νm η m P Q c j j le_rfl hPQ
  rw [he]
  constructor
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,(spectralOutgoingPolynomial_coeff_initial νp νm η m Q c j k i hjk
      (by omega)).1,sub_self]
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,(spectralOutgoingPolynomial_coeff_initial νp νm η m Q c j k i hjk
      (by omega)).2,sub_self]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralExpansionUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Independence of the truncation used to construct a coupled outgoing solution. -/

open Polynomial Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPolynomialJet_sub (U V : ℂ[X] × ℂ[X]) (t : ℝ) :
    circularPolynomialJet (U-V) t=circularPolynomialJet U t-circularPolynomialJet V t := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [circularPolynomialJet,radialExteriorPolynomialFunction,radialPolynomialEuler,
      derivative_sub,mul_sub]

theorem circularPolynomialJet_factor_decay (U : ℂ[X] × ℂ[X]) (j : ℕ)
    (hU : X^j ∣ U.1) (hV : X^j ∣ U.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖circularPolynomialJet U t‖ ≤ C*Real.exp (-(2*(j : ℝ))*t) := by
  obtain ⟨C,hC,hCb⟩ := radialPolynomialJet_factor_decay U.1 j hU
  obtain ⟨D,hD,hDb⟩ := radialPolynomialJet_factor_decay U.2 j hV
  refine ⟨max C D,le_max_of_le_left hC,?_⟩
  intro t ht
  change max ‖radialPolynomialJet U.1 t‖ ‖radialPolynomialJet U.2 t‖ ≤ _
  apply max_le
  · exact (hCb t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · exact (hDb t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

theorem circular_profile_expansions_difference (ν νp νm η b : ℂ) (n : ℕ)
    (c : ℂ × ℂ) (j k : ℕ) (hjk : j ≤ k) (v w : CircularTailSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖(circularPolynomialJet (spectralOutgoingPolynomial νp νm η n
          (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t)-
       (circularPolynomialJet (spectralOutgoingPolynomial νp νm η n
          (radialExteriorExpansion ν n b k) c k) t+circularUnweight (2*(k : ℝ)) w t)‖ ≤
        C*Real.exp (-(2*(j : ℝ))*t) := by
  let U := spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b j) c j
  let V := spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b k) c k
  have hPQ : X^j ∣ radialExteriorExpansion ν n b j-radialExteriorExpansion ν n b k := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,radialExteriorExpansion_coeff_initial ν n b j k i hjk (by omega),sub_self]
  obtain ⟨hU,hV⟩ := spectralOutgoingPolynomial_order_difference νp νm η n
    (radialExteriorExpansion ν n b j) (radialExteriorExpansion ν n b k) c j k hjk hPQ
  have hpow : (X : ℂ[X])^j ∣ X^(j+1) := pow_dvd_pow X (Nat.le_succ j)
  obtain ⟨C,hC,hCb⟩ := circularPolynomialJet_factor_decay (V-U) j
    (hpow.trans hU) (hpow.trans hV)
  refine ⟨C+‖v‖+‖w‖,by positivity,?_⟩
  intro t ht
  have hE : Real.exp (-(2*(k : ℝ))*t) ≤ Real.exp (-(2*(j : ℝ))*t) := by
    apply Real.exp_le_exp.mpr
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    nlinarith
  have hpoly : ‖circularPolynomialJet U t-circularPolynomialJet V t‖ ≤
      C*Real.exp (-(2*(j : ℝ))*t) := by
    simpa only [circularPolynomialJet_sub,norm_sub_rev] using hCb t ht
  change ‖(circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t)-
    (circularPolynomialJet V t+circularUnweight (2*(k : ℝ)) w t)‖ ≤ _
  have he : (circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t)-
      (circularPolynomialJet V t+circularUnweight (2*(k : ℝ)) w t)=
      (circularPolynomialJet U t-circularPolynomialJet V t)+
        circularUnweight (2*(j : ℝ)) v t-circularUnweight (2*(k : ℝ)) w t := by abel
  rw [he]
  calc
    _ ≤ ‖circularPolynomialJet U t-circularPolynomialJet V t‖+
        ‖circularUnweight (2*(j : ℝ)) v t‖+‖circularUnweight (2*(k : ℝ)) w t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C*Real.exp (-(2*(j : ℝ))*t)+Real.exp (-(2*(j : ℝ))*t)*‖v‖+
        Real.exp (-(2*(k : ℝ))*t)*‖w‖ :=
      add_le_add (add_le_add hpoly (circularUnweight_norm _ _ v)) (circularUnweight_norm _ _ w)
    _ ≤ C*Real.exp (-(2*(j : ℝ))*t)+Real.exp (-(2*(j : ℝ))*t)*‖v‖+
        Real.exp (-(2*(j : ℝ))*t)*‖w‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    _ = _ := by ring

theorem circular_outgoing_orders_unique (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (c : ℂ × ℂ) (j k : ℕ) (hjk : j ≤ k) (v w : CircularTailSpace)
    (M T : ℝ) (q : ℝ → ℂ) (Z W : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η n (q t) (Z t)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      (circularLeadingField t (W t)+circularBoundedField νp νm η n (q t) (W t)) t)
    (heZ : ∀ t, T ≤ t → Z t=circularPolynomialJet
      (spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b j) c j) t+
        circularUnweight (2*(j : ℝ)) v t)
    (heW : ∀ t, T ≤ t → W t=circularPolynomialJet
      (spectralOutgoingPolynomial νp νm η n (radialExteriorExpansion ν n b k) c k) t+
        circularUnweight (2*(k : ℝ)) w t)
    (hκ : circularFieldBound νp νm η n M < 2*(j : ℝ)) :
    ∀ t, max T 0 ≤ t → Z t=W t := by
  obtain ⟨C,_,hC⟩ := circular_profile_expansions_difference ν νp νm η b n c j k hjk v w
  intro t ht
  apply circular_fast_decay_unique νp νm η n hn M (2*(j : ℝ)) C (max T 0) q Z W
    (fun s hs => hq s ((le_max_left _ _).trans hs))
    (fun s hs => hZ s ((le_max_left _ _).trans hs))
    (fun s hs => hW s ((le_max_left _ _).trans hs)) _ hκ t ht
  intro s hs
  rw [heZ s ((le_max_left _ _).trans hs),heW s ((le_max_left _ _).trans hs)]
  exact hC s ((le_max_right _ _).trans hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local Lipschitz control of the actual odd-power coefficient pair. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralCoefficient_lipschitz (m : ℕ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q p : ℂ, ‖q‖ ≤ M → ‖p‖ ≤ M →
      ‖(spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p,
        spectralCrossCoefficient m q-spectralCrossCoefficient m p)‖ ≤ K*‖q-p‖ := by
  let F := fun q : ℂ => (spectralDiagonalCoefficient m q,spectralCrossCoefficient m q)
  have hF : ContDiff ℝ 1 F := by
    have hi : ContDiff ℝ 1 (fun q : ℂ => q) := contDiff_id
    have hs : ContDiff ℝ 1 (fun q : ℂ => star q) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
    exact ((contDiff_const.mul (hi.pow m)).mul (hs.pow m)).prodMk
      ((contDiff_const.mul (hi.pow (m+1))).mul (hs.pow (m-1)))
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : ℕ∞ω)≠0)
    (convex_closedBall (0 : ℂ) M) (isCompact_closedBall (0 : ℂ) M)
  refine ⟨K,K.coe_nonneg,?_⟩
  intro q p hq hp
  exact hK.norm_sub_le (by simpa only [Metric.mem_closedBall,dist_zero_right] using hq)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp)

theorem circularBoundedField_coefficient_difference (νp νm η : ℂ) (m : ℕ)
    (q p : ℂ) (z : E₄) :
    circularBoundedField νp νm η m q z-circularBoundedField νp νm η m p z=
      circularCoefficientAction
        (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p)
        (spectralCrossCoefficient m q-spectralCrossCoefficient m p) z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,circularCoefficientAction,Prod.fst_sub,Prod.snd_sub,star_sub]
  all_goals ring

theorem circularBoundedField_coefficient_lipschitz (m : ℕ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ νp νm η q p : ℂ, ‖q‖ ≤ M → ‖p‖ ≤ M → ∀ z : E₄,
      ‖circularBoundedField νp νm η m q z-circularBoundedField νp νm η m p z‖ ≤
        K*‖q-p‖*‖z‖ := by
  obtain ⟨K,hK,hLip⟩ := spectralCoefficient_lipschitz m M
  refine ⟨2*K,by positivity,?_⟩
  intro νp νm η q p hq hp z
  let A := spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p
  let B := spectralCrossCoefficient m q-spectralCrossCoefficient m p
  have hAB : ‖(A,B)‖ ≤ K*‖q-p‖ := hLip q p hq hp
  have hA : ‖A‖ ≤ K*‖q-p‖ := (norm_fst_le (A,B)).trans hAB
  have hB : ‖B‖ ≤ K*‖q-p‖ := (norm_snd_le (A,B)).trans hAB
  rw [circularBoundedField_coefficient_difference]
  calc
    _ ≤ (‖A‖+‖B‖)*‖z‖ := circularCoefficientAction_norm A B z
    _ ≤ (2*K*‖q-p‖)*‖z‖ := by gcongr; nlinarith
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularForcing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded normalized forcing from the actual profile expansion error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_circularBounded (F : ℝ → E₄) (hF : Continuous F)
    (M : ℝ) (hFM : ∀ t, ‖F t‖ ≤ M) :
    ∃ r : CircularTailSpace, ∀ t, circularTailEvaluation r t=F t := by
  let r₁ : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (F t).1) hF.fst M (fun t => (norm_fst_le (F t)).trans (hFM t))
  let r₂ : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (F t).2) hF.snd M (fun t => (norm_snd_le (F t)).trans (hFM t))
  exact ⟨(r₁,r₂),fun _ => rfl⟩

theorem exists_circular_weighted_coefficient_error (νp νm η : ℂ) (m : ℕ)
    (M κ : ℝ) (q p : ℝ → ℂ) (hq : Continuous q) (hp : Continuous p)
    (hqM : ∀ t, ‖q t‖ ≤ M) (hpM : ∀ t, ‖p t‖ ≤ M)
    (e : ℝ →ᵇ ℂ) (Z : CircularTailSpace)
    (hqe : ∀ t, 0 ≤ t → q t-p t=(Real.exp (-κ*t) : ℂ)*e t) :
    ∃ r : CircularTailSpace, ∀ t, 0 ≤ t →
      circularTailEvaluation r t=Real.exp (κ*t) •
        (circularBoundedField νp νm η m (q t) (circularTailEvaluation Z t)-
         circularBoundedField νp νm η m (p t) (circularTailEvaluation Z t)) := by
  obtain ⟨K,hK,hLip⟩ := circularBoundedField_coefficient_lipschitz m M
  let F : ℝ → E₄ := fun t => Real.exp (κ*max t 0) •
    (circularBoundedField νp νm η m (q (max t 0)) (circularTailEvaluation Z (max t 0))-
     circularBoundedField νp νm η m (p (max t 0)) (circularTailEvaluation Z (max t 0)))
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hZ := (circularTailEvaluation_continuous Z).comp hmax
  have hexp : Continuous (fun t : ℝ => Real.exp (κ*max t 0)) := by fun_prop
  have hF : Continuous F :=
    hexp.smul
      (((circularBoundedField_continuous νp νm η m).comp ((hq.comp hmax).prodMk hZ)).sub
       ((circularBoundedField_continuous νp νm η m).comp ((hp.comp hmax).prodMk hZ)))
  have hbound : ∀ t, ‖F t‖ ≤ K*‖e‖*‖Z‖ := by
    intro t
    let s := max t 0
    have hs : 0 ≤ s := le_max_right t 0
    have he : Real.exp (κ*s)*Real.exp (-κ*s)=1 := by
      rw [← Real.exp_add]
      simp
    have hdiff : ‖q s-p s‖ ≤ Real.exp (-κ*s)*‖e‖ := by
      rw [hqe s hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (e.norm_coe_le_norm s) (Real.exp_nonneg _)
    change ‖Real.exp (κ*s) • (_ : E₄)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (κ*s)*(K*‖q s-p s‖*‖circularTailEvaluation Z s‖) :=
        mul_le_mul_of_nonneg_left (hLip νp νm η (q s) (p s) (hqM s) (hpM s) _)
          (Real.exp_nonneg _)
      _ ≤ Real.exp (κ*s)*(K*(Real.exp (-κ*s)*‖e‖)*‖Z‖) := by
        gcongr
        exact circularTailEvaluation_norm Z s
      _ = K*‖e‖*‖Z‖ := by
        calc
          _ = (Real.exp (κ*s)*Real.exp (-κ*s))*(K*‖e‖*‖Z‖) := by ring
          _ = _ := by rw [he,one_mul]
  obtain ⟨r,hr⟩ := exists_circularBounded F hF (K*‖e‖*‖Z‖) hbound
  refine ⟨r,?_⟩
  intro t ht
  simpa only [F,max_eq_left ht] using hr t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of the approximate column and its normalized residual. -/

open scoped BoundedContinuousFunction
open Polynomial
namespace DefocusingNLS

theorem boundedCircularPolynomialJet_eq (U : ℂ[X] × ℂ[X]) (t : ℝ) (ht : 0 ≤ t) :
    circularTailEvaluation (boundedCircularPolynomialJet U) t=circularPolynomialJet U t := by
  change ((boundedRadialPolynomial U.1 t,
    boundedRadialPolynomial (radialPolynomialEuler U.1) t),
    (boundedRadialPolynomial U.2 t,
    boundedRadialPolynomial (radialPolynomialEuler U.2) t))=circularPolynomialJet U t
  simp only [boundedRadialPolynomial_nonneg _ t ht,circularPolynomialJet]

theorem exists_circular_normalized_residual (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    ∃ r : CircularTailSpace, ∀ t, 0 ≤ t →
      Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation r t=
        -circularPolynomialResidualJet νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j) t := by
  obtain ⟨R,hR⟩ := spectralOutgoingPolynomial_residual_factor νp νm η m P c j
  refine ⟨(boundedRadialResidual R.1,boundedRadialResidual R.2),?_⟩
  intro t ht
  simp only [circularTailEvaluation,boundedRadialResidual_apply,
    boundedRadialPolynomial_nonneg _ t ht,circularPolynomialResidualJet,
    Prod.smul_mk,Prod.neg_mk,smul_zero,neg_zero,Complex.real_smul,
    mul_neg,(hR t).1,(hR t).2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingExistence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact normalized slow columns for a profile with the required finite expansion. -/

open Filter
open scoped BoundedContinuousFunction
open Polynomial
namespace DefocusingNLS

theorem exists_circular_outgoing_expansion (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (M : ℝ) (q : ℝ → ℂ)
    (hq : Continuous q) (hqM : ∀ t, ‖q t‖ ≤ M)
    (hj : circularFieldBound νp νm η m M < 2*(j : ℝ)) (e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-radialExteriorPolynomialFunction P t=
      (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      HasDerivAt (fun s => circularPolynomialJet
        (spectralOutgoingPolynomial νp νm η m P c j) s+circularUnweight (2*(j : ℝ)) v s)
        (circularLeadingField t (circularPolynomialJet
          (spectralOutgoingPolynomial νp νm η m P c j) t+circularUnweight (2*(j : ℝ)) v t)+
          circularBoundedField νp νm η m (q t) (circularPolynomialJet
            (spectralOutgoingPolynomial νp νm η m P c j) t+circularUnweight (2*(j : ℝ)) v t)) t := by
  let U := spectralOutgoingPolynomial νp νm η m P c j
  let Z := boundedCircularPolynomialJet U
  let p := boundedRadialPolynomial P
  have hpM : ∀ t, ‖p t‖ ≤ max M ‖p‖ :=
    fun t => (p.norm_coe_le_norm t).trans (le_max_right _ _)
  have hqM' : ∀ t, ‖q t‖ ≤ max M ‖p‖ :=
    fun t => (hqM t).trans (le_max_left _ _)
  obtain ⟨rE,hrE⟩ := exists_circular_weighted_coefficient_error νp νm η m
    (max M ‖p‖) (2*(j : ℝ)) q p hq p.continuous hqM' hpM e Z (by
      intro t ht
      simpa only [p,boundedRadialPolynomial_nonneg P t ht] using hqe t ht)
  obtain ⟨rR,hrR⟩ := exists_circular_normalized_residual νp νm η m P c j
  have hr : ∀ t, 0 ≤ t →
      Real.exp (-(2*(j : ℝ))*t) • circularTailEvaluation (rE+rR) t=
        (circularBoundedField νp νm η m (q t) (circularPolynomialJet U t)-
          circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
            (circularPolynomialJet U t))-circularPolynomialResidualJet νp νm η m P U t := by
    intro t ht
    have he : Real.exp (-(2*(j : ℝ))*t)*Real.exp ((2*(j : ℝ))*t)=1 := by
      rw [← Real.exp_add]
      simp
    have hadd : circularTailEvaluation (rE+rR) t=
        circularTailEvaluation rE t+circularTailEvaluation rR t := rfl
    rw [hadd,smul_add,hrE t ht,smul_smul,he,one_smul,hrR t ht]
    rw [show circularTailEvaluation Z t=circularPolynomialJet U t from
      boundedCircularPolynomialJet_eq U t ht]
    rw [show p t=radialExteriorPolynomialFunction P t from
      boundedRadialPolynomial_nonneg P t ht]
    rfl
  obtain ⟨v,_,hv⟩ := exists_circularPolynomial_solution νp νm η m hm P U M
    (2*(j : ℝ)) 0 q hq hqM hj (rE+rR) hr
  exact ⟨v,hv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAllOrders
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! One exact outgoing solution realizes every sufficiently accurate profile expansion. -/

open Polynomial Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_circular_allOrders (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (c : ℂ × ℂ) (q : ℝ →ᵇ ℂ)
    (hP : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ e : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      q t-radialExteriorPolynomialFunction (radialExteriorExpansion ν n b j) t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ Y : ℝ → E₄,
      (∀ t, 0 ≤ t → HasDerivAt Y
        (circularLeadingField t (Y t)+circularBoundedField νp νm η n (q t) (Y t)) t) ∧
      Tendsto Y atTop (nhds ((c.1,0),(c.2,0))) ∧
      ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
        Y t=circularPolynomialJet (spectralOutgoingPolynomial νp νm η n
          (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t := by
  let C := circularFieldBound νp νm η n ‖q‖
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  have hgap (j : ℕ) (hj : N ≤ j) : C < 2*(j : ℝ) := by
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hpos : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  obtain ⟨j₀,hNj₀,e₀,he₀⟩ := hP N
  let P₀ := radialExteriorExpansion ν n b j₀
  let U₀ := spectralOutgoingPolynomial νp νm η n P₀ c j₀
  obtain ⟨v₀,hv₀⟩ := exists_circular_outgoing_expansion νp νm η n hn P₀ c j₀ ‖q‖ q
    q.continuous q.norm_coe_le_norm (hgap j₀ hNj₀) e₀ he₀
  let Y₀ := fun t => circularPolynomialJet U₀ t+circularUnweight (2*(j₀ : ℝ)) v₀ t
  have hlim : Tendsto Y₀ atTop (nhds ((c.1,0),(c.2,0))) := by
    have hjpos : 0 < 2*(j₀ : ℝ) := lt_of_le_of_lt
      (circularFieldBound_nonneg νp νm η n ‖q‖) (hgap j₀ hNj₀)
    have hl := (circularPolynomialJet_tendsto U₀).add
      (circularUnweight_tendsto (2*(j₀ : ℝ)) hjpos v₀)
    have hc := spectralOutgoingPolynomial_constant νp νm η n P₀ c j₀
    simpa only [Y₀,U₀,hc.1,hc.2,add_zero] using hl
  refine ⟨Y₀,hv₀,hlim,?_⟩
  intro J
  obtain ⟨j,hj,e,he⟩ := hP (max J j₀)
  have hj₀j : j₀ ≤ j := (le_max_right _ _).trans hj
  have hNj : N ≤ j := hNj₀.trans hj₀j
  let P := radialExteriorExpansion ν n b j
  let U := spectralOutgoingPolynomial νp νm η n P c j
  obtain ⟨v,hv⟩ := exists_circular_outgoing_expansion νp νm η n hn P c j ‖q‖ q
    q.continuous q.norm_coe_le_norm (hgap j hNj) e he
  let Y := fun t => circularPolynomialJet U t+circularUnweight (2*(j : ℝ)) v t
  have hsame := circular_outgoing_orders_unique ν νp νm η b n hn c j₀ j hj₀j v₀ v
    ‖q‖ 0 q Y₀ Y (fun t _ => q.norm_coe_le_norm t) hv₀ hv
    (fun _ _ => rfl) (fun _ _ => rfl) (hgap j₀ hNj₀)
  refine ⟨j,(le_max_left _ _).trans hj,v,?_⟩
  intro t ht
  exact hsame t (by simpa only [max_self] using ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward circular integral is a bounded complex-linear operator. -/

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTailCLM_norm (κ : ℝ) (hκ : 0 < κ) :
    ‖circularTailCLM κ hκ‖ ≤ 1/κ := by
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex-linear coefficient operators and their polynomial dependence on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularFieldOperator_evaluation (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldOperator νp νm η m hm q v) t=
      circularBoundedField νp νm η m (q t) (circularTailEvaluation v t) := rfl

theorem circularFieldOperator_norm (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) :
    ‖circularFieldOperator νp νm η m hm q‖ ≤ circularFieldBound νp νm η m ‖q‖ := by
  exact LinearMap.mkContinuous_norm_le _ (circularFieldBound_nonneg νp νm η m ‖q‖) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic dependence of the actual coupled coefficient operator on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

local instance instIsBoundedSMulComplexContinuousLinearMapIdCircularTailSpace : IsBoundedSMul ℂ (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := CircularTailSpace →L[ℂ] CircularTailSpace))

theorem circularBoundedField_shift_eq (νp νm η lam : ℂ) (m : ℕ) (q : ℂ) (z : E₄) :
    circularBoundedField (νp-2*lam) (νm-2*lam) η m q z=
      circularBoundedField νp νm η m q z+
      (lam/2) • (circularBoundedField (νp-2) (νm-2) η m q z-
        circularBoundedField (νp+2) (νm+2) η m q z)+
      (lam^2/2) • (circularBoundedField (νp-2) (νm-2) η m q z+
        circularBoundedField (νp+2) (νm+2) η m q z-
        (2 : ℂ) • circularBoundedField νp νm η m q z) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals ring

theorem circularFieldOperator_shift_eq (νp νm η lam : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) :
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q=
      circularFieldOperator νp νm η m hm q+
      (lam/2) • (circularFieldOperator (νp-2) (νm-2) η m hm q-
        circularFieldOperator (νp+2) (νm+2) η m hm q)+
      (lam^2/2) • (circularFieldOperator (νp-2) (νm-2) η m hm q+
        circularFieldOperator (νp+2) (νm+2) η m hm q-
        (2 : ℂ) • circularFieldOperator νp νm η m hm q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro t
    exact congrArg Prod.fst (circularBoundedField_shift_eq νp νm η lam m (q t)
      (circularTailEvaluation v t))
  · apply BoundedContinuousFunction.ext
    intro t
    exact congrArg Prod.snd (circularBoundedField_shift_eq νp νm η lam m (q t)
      (circularTailEvaluation v t))

theorem circularFieldOperator_analyticAt (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun lam => circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q) z := by
  simp_rw [circularFieldOperator_shift_eq]
  have hi : AnalyticAt ℂ (fun lam : ℂ => lam) z := analyticAt_id
  exact (analyticAt_const.add (hi.div_const.smul analyticAt_const)).add
    ((hi.pow 2).div_const.smul analyticAt_const)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralResolventAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted spectral correction resolvent is holomorphic wherever the tail contracts. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularCorrection_isUnit (κ : ℝ) (hκ : 0 < κ) (νp νm η : ℂ)
    (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (hgap : circularFieldBound νp νm η m ‖q‖ < κ) :
    IsUnit (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q) := by
  have hn : ‖circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q‖ < 1 := by
    calc
      _ ≤ ‖circularTailCLM κ hκ‖*‖circularFieldOperator νp νm η m hm q‖ :=
        (circularTailCLM κ hκ).opNorm_comp_le (circularFieldOperator νp νm η m hm q)
      _ ≤ (1/κ)*circularFieldBound νp νm η m ‖q‖ :=
        mul_le_mul (circularTailCLM_norm κ hκ) (circularFieldOperator_norm νp νm η m hm q)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
      _ < 1 := by rw [one_div_mul_eq_div]; exact (div_lt_one hκ).mpr hgap
  convert! (isUnit_one_sub_of_norm_lt_one
    (R := CircularTailSpace →L[ℂ] CircularTailSpace)
    (x := circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q) (by convert! hn))

theorem circularCorrectionResolvent_analyticAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ)
    (hgap : circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < κ) :
    AnalyticAt ℂ (circularCorrectionResolvent κ hκ νp νm η m hm q) z := by
  let D := fun lam => 1-circularTailCLM κ hκ*
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q
  have hp : AnalyticAt ℂ (fun lam => circularTailCLM κ hκ*
      circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q) z := by
    convert! (AnalyticAt.mul (𝕜 := ℂ) (A := CircularTailSpace →L[ℂ] CircularTailSpace) (z := z)
      (f := fun _ : ℂ => circularTailCLM κ hκ)
      (g := fun lam => circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q)
      (by exact analyticAt_const)
      (by convert! circularFieldOperator_analyticAt νp νm η m hm q z))
  have hD : AnalyticAt ℂ D z := by
    convert! (analyticAt_const (v := (1 : CircularTailSpace →L[ℂ] CircularTailSpace))).sub
      hp
  have hu : IsUnit (D z) := circularCorrection_isUnit κ hκ _ _ η m hm q hgap
  have hi : AnalyticAt ℂ Ring.inverse (D z) := by
    have hi := analyticAt_inverse (𝕜 := ℂ)
      (A := CircularTailSpace →L[ℂ] CircularTailSpace)
      (by convert! hu.unit)
    convert! hi using 1
    all_goals try with_reducible_and_instances rfl
  exact hi.comp hD

theorem circularCorrectionResolvent_solve (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (lam : ℂ)
    (hgap : circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < κ)
    (r : CircularTailSpace) :
    let v := circularCorrectionResolvent κ hκ νp νm η m hm q lam (circularTailCLM κ hκ r)
    v=circularTailCLM κ hκ (circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q v+r) := by
  intro v
  have hu := circularCorrection_isUnit κ hκ (νp-2*lam) (νm-2*lam) η m hm q hgap
  have he := congrArg (fun A : CircularTailSpace →L[ℂ] CircularTailSpace =>
    A (circularTailCLM κ hκ r)) (Ring.mul_inverse_cancel _ hu)
  change v-circularTailCLM κ hκ
    (circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q v)=circularTailCLM κ hκ r at he
  rw [map_add]
  simpa only [add_comm] using sub_eq_iff_eq_add.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic forcing gives the actual bounded spectral correction, with its equation and estimate. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "End₄" => CircularTailSpace →L[ℂ] CircularTailSpace

theorem circularResolvedCorrection_analyticAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < κ) :
    AnalyticAt ℂ (circularResolvedCorrection κ hκ νp νm η m hm q r) z := by
  have hi := circularCorrectionResolvent_analyticAt κ hκ νp νm η m hm q z hgap
  have ht : AnalyticAt ℂ (fun lam => circularTailCLM κ hκ (r lam)) z := by
    convert! ((circularTailCLM κ hκ).analyticAt (r z)).comp hr
  have ha : AnalyticAt ℂ (fun p : End₄ × CircularTailSpace => p.1 p.2)
      (circularCorrectionResolvent κ hκ νp νm η m hm q z,circularTailCLM κ hκ (r z)) := by
    convert! ((ContinuousLinearMap.apply ℂ CircularTailSpace).flip).analyticAt_bilinear
      (circularCorrectionResolvent κ hκ νp νm η m hm q z,circularTailCLM κ hκ (r z))
  exact ha.comp₂ hi ht

theorem circularResolvedCorrection_hasDerivAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (lam : ℂ)
    (hgap : circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r lam
    HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (circularTailEvaluation v t)+
        circularTailEvaluation (r lam) t) t := by
  intro v
  let B := circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q
  have hv : circularTail κ hκ (B v+r lam)=v :=
    (circularCorrectionResolvent_solve κ hκ νp νm η m hm q lam hgap (r lam)).symm
  have hd := circularTail_hasDerivAt κ hκ (B v+r lam) t
  dsimp only at hd
  rw [hv] at hd
  apply hd.congr_deriv
  have he := circularFieldOperator_evaluation (νp-2*lam) (νm-2*lam) η m hm q v t
  change circularTailEvaluation (B v) t=_ at he
  rw [← he]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularTailEvaluation,circularLeadingField,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,BoundedContinuousFunction.add_apply]
    abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic coefficients of the finite slow-column expansions. -/

open Polynomial
namespace DefocusingNLS

theorem polynomial_mul_coeff_analytic (A : ℂ[X]) (U : ℂ → ℂ[X]) (z : ℂ)
    (hU : ∀ k, AnalyticAt ℂ (fun lam => (U lam).coeff k) z) (k : ℕ) :
    AnalyticAt ℂ (fun lam => (A*U lam).coeff k) z := by
  simp_rw [Polynomial.coeff_mul]
  exact (Finset.HasAntidiagonal.antidiagonal k).analyticAt_fun_sum (fun i _ => analyticAt_const.mul (hU i.2))

theorem spectralPolynomialResidual_coeff_analytic (h η : ℂ) (ν : ℂ → ℂ)
    (A B : ℂ[X]) (U V : ℂ → ℂ[X]) (z : ℂ) (hν : AnalyticAt ℂ ν z)
    (hU : ∀ k, AnalyticAt ℂ (fun lam => (U lam).coeff k) z)
    (hV : ∀ k, AnalyticAt ℂ (fun lam => (V lam).coeff k) z) (k : ℕ) :
    AnalyticAt ℂ (fun lam => (spectralPolynomialResidual h (ν lam) η A B (U lam) (V lam)).coeff k) z := by
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative]
  exact (((((analyticAt_const.mul (analyticAt_const.mul (hU k))).add
    (((analyticAt_const.mul hν).add analyticAt_const).mul (analyticAt_const.mul (hU k)))).add
    ((hν.mul (hν.add analyticAt_const) |>.sub analyticAt_const).mul (hU k))).sub
    (analyticAt_const.mul ((hU (k+1)).mul analyticAt_const))).sub
    (polynomial_mul_coeff_analytic A U z hU k)).sub
    (polynomial_mul_coeff_analytic B V z hV k)

theorem spectralOutgoingPolynomial_coeff_analytic (νp νm : ℂ → ℂ) (η : ℂ)
    (m : ℕ) (P : ℂ[X]) (c : ℂ × ℂ) (z : ℂ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) (j k : ℕ) :
    AnalyticAt ℂ (fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).1.coeff k) z ∧
    AnalyticAt ℂ (fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).2.coeff k) z := by
  induction j generalizing k with
  | zero => exact ⟨analyticAt_const,analyticAt_const⟩
  | succ j ih =>
    let Up := fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).1
    let Um := fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).2
    have hRp := spectralPolynomialResidual_coeff_analytic 1 η νp
      (spectralDiagonalPolynomial m P) (spectralCrossPolynomial m P) Up Um z hp
      (fun k => (ih k).1) (fun k => (ih k).2) j
    have hRm := spectralPolynomialResidual_coeff_analytic (-1) η νm
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) Um Up z hm
      (fun k => (ih k).2) (fun k => (ih k).1) j
    constructor
    · change AnalyticAt ℂ (fun lam => (Up lam).coeff k+
        (monomial (j+1) ((spectralPolynomialResidualPair (νp lam) (νm lam) η m P
          (Up lam,Um lam)).1.coeff j/(Complex.I*(j+1 : ℕ)))).coeff k) z
      simp only [coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        exact (ih k).1.add hRp.div_const
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).1
    · change AnalyticAt ℂ (fun lam => (Um lam).coeff k+
        (monomial (j+1) ((spectralPolynomialResidualPair (νp lam) (νm lam) η m P
          (Up lam,Um lam)).2.coeff j/(-Complex.I*(j+1 : ℕ)))).coeff k) z
      simp only [coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        exact (ih k).2.add hRm.div_const
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedPolynomialAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite holomorphic coefficient families define holomorphic bounded exterior data. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomial_finite (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    boundedRadialPolynomial P=
      ∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialPolynomial (X^k) := by
  apply BoundedContinuousFunction.ext
  intro t
  change P.eval (radialExteriorClampedVariable t : ℂ)=
    (BoundedContinuousFunction.evalCLM ℂ t)
      (∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialPolynomial (X^k))
  simp only [map_sum,map_smul,BoundedContinuousFunction.evalCLM_apply,
    boundedRadialPolynomial_apply,smul_eq_mul,eval_pow,eval_X]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) _

theorem boundedRadialPolynomial_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => boundedRadialPolynomial (P lam)) z := by
  have he : (fun lam => boundedRadialPolynomial (P lam))=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k • boundedRadialPolynomial (X^k) := by
    funext lam
    exact boundedRadialPolynomial_finite (P lam) d (hd lam)
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).smul analyticAt_const)

theorem polynomial_eval_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z x : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => (P lam).eval x) z := by
  have he : (fun lam => (P lam).eval x)=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k*x^k := by
    funext lam
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd lam)) x
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).mul analyticAt_const)

theorem spectralPolynomialJet_analyticAt (νp νm : ℂ → ℂ) (η : ℂ)
    (m : ℕ) (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (z : ℂ) (t : ℝ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) :
    AnalyticAt ℂ (fun lam => circularPolynomialJet
      (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j) t) z := by
  let U := fun lam => spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j
  have hd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp lam) (νm lam) η m P c j
  have hc (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic νp νm η m P c z hp hm j k
  have hEuler (Q : ℂ[X]) (hQ : Q.natDegree ≤ j) : (radialPolynomialEuler Q).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff,coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hk),mul_zero]
  have h1 := polynomial_eval_analyticAt (fun lam => (U lam).1) j z
    (Real.exp (-2*t) : ℂ) (fun lam => (hd lam).1) (fun k => (hc k).1)
  have h2 := polynomial_eval_analyticAt (fun lam => (U lam).2) j z
    (Real.exp (-2*t) : ℂ) (fun lam => (hd lam).2) (fun k => (hc k).2)
  have h1' := polynomial_eval_analyticAt (fun lam => radialPolynomialEuler (U lam).1) j z
    (Real.exp (-2*t) : ℂ) (fun lam => hEuler _ (hd lam).1) (fun k => by
      simp only [radialPolynomialEuler_coeff]
      exact analyticAt_const.mul (hc k).1)
  have h2' := polynomial_eval_analyticAt (fun lam => radialPolynomialEuler (U lam).2) j z
    (Real.exp (-2*t) : ℂ) (fun lam => hEuler _ (hd lam).2) (fun k => by
      simp only [radialPolynomialEuler_coeff]
      exact analyticAt_const.mul (hc k).2)
  exact (h1.prod h1').prod (h2.prod h2')

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientForcing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient functions for the normalized actual-profile error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_bounded_normalized_coefficients (m : ℕ) (κ : ℝ)
    (q p e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-p t=(Real.exp (-κ*t) : ℂ)*e t) :
    ∃ A B : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      A t=(Real.exp (κ*t) : ℂ)*(spectralDiagonalCoefficient m (q t)-
        spectralDiagonalCoefficient m (p t)) ∧
      B t=(Real.exp (κ*t) : ℂ)*(spectralCrossCoefficient m (q t)-
        spectralCrossCoefficient m (p t)) := by
  let M := max ‖q‖ ‖p‖
  obtain ⟨K,hK,hLip⟩ := spectralCoefficient_lipschitz m M
  let F : ℝ → ℂ × ℂ := fun t => Real.exp (κ*max t 0) •
    (spectralDiagonalCoefficient m (q (max t 0))-spectralDiagonalCoefficient m (p (max t 0)),
     spectralCrossCoefficient m (q (max t 0))-spectralCrossCoefficient m (p (max t 0)))
  have hF : Continuous F := by
    dsimp [F,spectralDiagonalCoefficient,spectralCrossCoefficient]
    fun_prop
  have hbound (t : ℝ) : ‖F t‖ ≤ K*‖e‖ := by
    let s := max t 0
    have hs : 0 ≤ s := le_max_right t 0
    have he : Real.exp (κ*s)*Real.exp (-κ*s)=1 := by
      rw [← Real.exp_add]
      simp
    have hdiff : ‖q s-p s‖ ≤ Real.exp (-κ*s)*‖e‖ := by
      rw [hqe s hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (e.norm_coe_le_norm s) (Real.exp_nonneg _)
    change ‖Real.exp (κ*s) • (_ : ℂ × ℂ)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (κ*s)*(K*‖q s-p s‖) :=
        mul_le_mul_of_nonneg_left (hLip (q s) (p s)
          ((q.norm_coe_le_norm s).trans (le_max_left _ _))
          ((p.norm_coe_le_norm s).trans (le_max_right _ _))) (Real.exp_nonneg _)
      _ ≤ Real.exp (κ*s)*(K*(Real.exp (-κ*s)*‖e‖)) := by gcongr
      _ = K*‖e‖ := by
        calc
          _ = (Real.exp (κ*s)*Real.exp (-κ*s))*(K*‖e‖) := by ring
          _ = _ := by rw [he,one_mul]
  let G : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup F hF (K*‖e‖) hbound
  refine ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).compLeftContinuousBounded ℝ G,
    (ContinuousLinearMap.snd ℂ ℂ ℂ).compLeftContinuousBounded ℝ G,?_⟩
  intro t ht
  change (F t).1=_ ∧ (F t).2=_
  simp [F,max_eq_left ht,Complex.real_smul]

theorem circularCoefficientForcing_analyticAt (A B : ℝ →ᵇ ℂ)
    (f g : ℂ → ℝ →ᵇ ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun lam => circularCoefficientForcing A B (f lam) (g lam)) z := by
  have hp : AnalyticAt ℂ (fun lam => A*f lam+B*g lam) z :=
    (analyticAt_const.mul hf).add (analyticAt_const.mul hg)
  have hm : AnalyticAt ℂ (fun lam => star A*g lam+star B*f lam) z :=
    (analyticAt_const.mul hg).add (analyticAt_const.mul hf)
  exact (((boundedZeroFirst).analyticAt _).comp hp).prod
    (((boundedZeroFirst).analyticAt _).comp hm)

theorem circularCoefficientForcing_evaluation (A B f g : ℝ →ᵇ ℂ) (t : ℝ) :
    circularTailEvaluation (circularCoefficientForcing A B f g) t=
      circularCoefficientAction (A t) (B t) ((f t,0),(g t,0)) := rfl

theorem circularCoefficientForcing_normalized (A B f g : ℝ →ᵇ ℂ)
    (νp νm η : ℂ) (m : ℕ) (κ t : ℝ) (q p : ℂ)
    (Z : (ℂ × ℂ) × (ℂ × ℂ)) (hf : f t=Z.1.1) (hg : g t=Z.2.1)
    (hA : A t=(Real.exp (κ*t) : ℂ)*
      (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p))
    (hB : B t=(Real.exp (κ*t) : ℂ)*
      (spectralCrossCoefficient m q-spectralCrossCoefficient m p)) :
    circularTailEvaluation (circularCoefficientForcing A B f g) t=
      Real.exp (κ*t) • (circularBoundedField νp νm η m q Z-
        circularBoundedField νp νm η m p Z) := by
  rw [circularCoefficientForcing_evaluation,circularBoundedField_coefficient_difference,hA,hB,hf,hg]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularCoefficientAction,Prod.smul_mk,Complex.real_smul,star_mul,
      Complex.star_def,Complex.conj_ofReal]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A canonical, holomorphic choice of the normalized finite spectral residual. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralDropPolynomial_coeff (P : ℂ[X]) (j k : ℕ) :
    (spectralDropPolynomial P j).coeff k=P.coeff (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [spectralDropPolynomial,Function.iterate_succ_apply',coeff_divX]
    change (spectralDropPolynomial P j).coeff (k+1)=_
    rw [ih]
    congr 1
    omega

theorem spectralDropPolynomial_factor (P : ℂ[X]) (j : ℕ) (hj : X^j ∣ P) :
    X^j*spectralDropPolynomial P j=P := by
  obtain ⟨Q,hQ⟩ := hj
  have hdrop : spectralDropPolynomial P j=Q := by
    ext k
    rw [spectralDropPolynomial_coeff,hQ,coeff_X_pow_mul]
  rw [hdrop]
  exact hQ.symm

theorem spectralDropPolynomial_degree (P : ℂ[X]) (j : ℕ) :
    (spectralDropPolynomial P j).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [spectralDropPolynomial_coeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem spectralPolynomialResidual_degree (h ν η : ℂ) (A B U V : ℂ[X])
    (j : ℕ) (hU : U.natDegree ≤ j) (hV : V.natDegree ≤ j) :
    (spectralPolynomialResidual h ν η A B U V).natDegree ≤ j+A.natDegree+B.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hu : U.coeff k=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu' : U.coeff (k+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ha : (A*U).coeff k=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))
  have hb : (B*V).coeff k=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hu,hu',ha,hb,mul_zero,zero_mul,
    add_zero,sub_zero]

theorem boundedRadialResidual_finite (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    boundedRadialResidual P=
      ∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialResidual (X^k) := by
  apply BoundedContinuousFunction.ext
  intro t
  change (0,-P.eval (radialExteriorClampedVariable t : ℂ))=
    (BoundedContinuousFunction.evalCLM ℂ t)
      (∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialResidual (X^k))
  rw [map_sum]
  simp only [map_smul,BoundedContinuousFunction.evalCLM_apply,boundedRadialResidual_apply,
    boundedRadialPolynomial_apply,eval_pow,eval_X,Prod.smul_mk,
    smul_eq_mul,mul_neg]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp
  · simp only [Prod.snd_sum,Finset.sum_neg_distrib]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

theorem boundedRadialResidual_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => boundedRadialResidual (P lam)) z := by
  have he : (fun lam => boundedRadialResidual (P lam))=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k • boundedRadialResidual (X^k) := by
    funext lam
    exact boundedRadialResidual_finite (P lam) d (hd lam)
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).smul analyticAt_const)

theorem spectralNormalizedResidual_eq (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(2*(j : ℝ))*t) •
        circularTailEvaluation (spectralNormalizedResidual νp νm η m P c j) t=
      -circularPolynomialResidualJet νp νm η m P
        (spectralOutgoingPolynomial νp νm η m P c j) t := by
  let R := spectralPolynomialResidualPair νp νm η m P
    (spectralOutgoingPolynomial νp νm η m P c j)
  have hd := spectralOutgoingPolynomial_residual νp νm η m P c j
  have hp := spectralDropPolynomial_factor R.1 j hd.1
  have hm := spectralDropPolynomial_factor R.2 j hd.2
  have he : (Real.exp (-(2*(j : ℝ))*t) : ℂ)=
      (Real.exp (-2*t) : ℂ)^j := by
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  have hfactor (Q : ℂ[X]) (hQ : X^j*spectralDropPolynomial Q j=Q) :
      radialExteriorPolynomialFunction Q t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*
          radialExteriorPolynomialFunction (spectralDropPolynomial Q j) t := by
    conv_lhs => rw [← hQ]
    simp only [radialExteriorPolynomialFunction,eval_mul,eval_pow,eval_X,he]
  have hp' := hfactor R.1 hp
  have hm' := hfactor R.2 hm
  change Real.exp (-(2*(j : ℝ))*t) •
    ((0,-boundedRadialPolynomial (spectralDropPolynomial R.1 j) t),
     (0,-boundedRadialPolynomial (spectralDropPolynomial R.2 j) t))=
    -((0,radialExteriorPolynomialFunction R.1 t),(0,radialExteriorPolynomialFunction R.2 t))
  simp only [boundedRadialPolynomial_nonneg _ t ht,Prod.smul_mk,Prod.neg_mk,
    smul_zero,neg_zero,Complex.real_smul,mul_neg,hp',hm']

theorem spectralNormalizedResidual_analyticAt (νp νm : ℂ → ℂ) (η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (z : ℂ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) :
    AnalyticAt ℂ (fun lam => spectralNormalizedResidual (νp lam) (νm lam) η m P c j) z := by
  let U := fun lam => spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j
  let A := spectralDiagonalPolynomial m P
  let B := spectralCrossPolynomial m P
  let A' := Polynomial.mapRingHom (starRingEnd ℂ) A
  let B' := Polynomial.mapRingHom (starRingEnd ℂ) B
  have hU (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic νp νm η m P c z hp hm j k
  have hUd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp lam) (νm lam) η m P c j
  have hplus : AnalyticAt ℂ (fun lam => boundedRadialResidual
      (spectralDropPolynomial (spectralPolynomialResidual 1 (νp lam) η A B
        (U lam).1 (U lam).2) j)) z := by
    apply boundedRadialResidual_analyticAt _ (j+A.natDegree+B.natDegree) z
    · intro lam
      exact (spectralDropPolynomial_degree _ j).trans
        (spectralPolynomialResidual_degree _ _ _ _ _ _ _ j (hUd lam).1 (hUd lam).2)
    · intro k
      simp only [spectralDropPolynomial_coeff]
      exact spectralPolynomialResidual_coeff_analytic 1 η νp A B
        (fun lam => (U lam).1) (fun lam => (U lam).2) z hp
        (fun k => (hU k).1) (fun k => (hU k).2) (k+j)
  have hminus : AnalyticAt ℂ (fun lam => boundedRadialResidual
      (spectralDropPolynomial (spectralPolynomialResidual (-1) (νm lam) η A' B'
        (U lam).2 (U lam).1) j)) z := by
    apply boundedRadialResidual_analyticAt _ (j+A'.natDegree+B'.natDegree) z
    · intro lam
      exact (spectralDropPolynomial_degree _ j).trans
        (spectralPolynomialResidual_degree _ _ _ _ _ _ _ j (hUd lam).2 (hUd lam).1)
    · intro k
      simp only [spectralDropPolynomial_coeff]
      exact spectralPolynomialResidual_coeff_analytic (-1) η νm A' B'
        (fun lam => (U lam).2) (fun lam => (U lam).1) z hm
        (fun k => (hU k).2) (fun k => (hU k).1) (k+j)
  exact hplus.prod hminus

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The entire bounded forcing family for the actual-profile slow-column construction. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralAnalyticTailData_analyticAt (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B : ℝ →ᵇ ℂ) (z : ℂ) :
    AnalyticAt ℂ (spectralAnalyticTailData νp νm η m P c j A B) z := by
  have hp : AnalyticAt ℂ (fun lam : ℂ => νp-2*lam) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hm : AnalyticAt ℂ (fun lam : ℂ => νm-2*lam) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hc (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic
    (fun lam => νp-2*lam) (fun lam => νm-2*lam) η m P c z hp hm j k
  have hd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp-2*lam) (νm-2*lam) η m P c j
  exact (circularCoefficientForcing_analyticAt A B _ _ z
    (boundedRadialPolynomial_analyticAt _ j z (fun lam => (hd lam).1) (fun k => (hc k).1))
    (boundedRadialPolynomial_analyticAt _ j z (fun lam => (hd lam).2) (fun k => (hc k).2))).add
      (spectralNormalizedResidual_analyticAt _ _ η m P c j z hp hm)

theorem spectralAnalyticTailData_normalized (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B q : ℝ →ᵇ ℂ)
    (hAB : ∀ t, 0 ≤ t →
      A t=(Real.exp ((2*(j : ℝ))*t) : ℂ)*(spectralDiagonalCoefficient m (q t)-
        spectralDiagonalCoefficient m (boundedRadialPolynomial P t)) ∧
      B t=(Real.exp ((2*(j : ℝ))*t) : ℂ)*(spectralCrossCoefficient m (q t)-
        spectralCrossCoefficient m (boundedRadialPolynomial P t)))
    (lam : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    let U := spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j
    Real.exp (-(2*(j : ℝ))*t) •
        circularTailEvaluation (spectralAnalyticTailData νp νm η m P c j A B lam) t=
      (circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (circularPolynomialJet U t)-
        circularBoundedField (νp-2*lam) (νm-2*lam) η m
          (radialExteriorPolynomialFunction P t) (circularPolynomialJet U t))-
        circularPolynomialResidualJet (νp-2*lam) (νm-2*lam) η m P U t := by
  intro U
  have he := circularCoefficientForcing_normalized A B
    (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)
    (νp-2*lam) (νm-2*lam) η m (2*(j : ℝ)) t (q t) (boundedRadialPolynomial P t)
    (circularPolynomialJet U t)
    (boundedRadialPolynomial_nonneg U.1 t ht) (boundedRadialPolynomial_nonneg U.2 t ht)
    (hAB t ht).1 (hAB t ht).2
  have hexp : Real.exp (-(2*(j : ℝ))*t)*Real.exp ((2*(j : ℝ))*t)=1 := by
    rw [← Real.exp_add]
    simp
  change Real.exp (-(2*(j : ℝ))*t) •
    (circularTailEvaluation (circularCoefficientForcing A B
      (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)) t+
     circularTailEvaluation (spectralNormalizedResidual (νp-2*lam) (νm-2*lam) η m P c j) t)=_
  rw [smul_add,he,smul_smul,hexp,one_smul,spectralNormalizedResidual_eq _ _ _ _ _ _ _ t ht,
    boundedRadialPolynomial_nonneg P t ht]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing columns are locally holomorphic on every contracting parameter region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularUnweight_analyticAt (κ t : ℝ) (v : ℂ → CircularTailSpace) (z : ℂ)
    (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun lam => circularUnweight κ (v lam) t) z := by
  have he : (fun lam => circularUnweight κ (v lam) t)=
      fun lam => (Real.exp (-κ*t) : ℂ) • circularTailEvaluationCLM t (v lam) := by
    funext lam
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [circularUnweight,circularTailEvaluation,circularTailEvaluationCLM,
        ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
        BoundedContinuousFunction.evalCLM_apply,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,
        Complex.real_smul,smul_eq_mul]
  rw [he]
  have hc : AnalyticAt ℂ (fun _ : ℂ => (Real.exp (-κ*t) : ℂ)) z := analyticAt_const
  convert! hc.smul (((circularTailEvaluationCLM t).analyticAt (v z)).comp hv)

theorem exists_holomorphic_circular_outgoing (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (hj : 0 < j)
    (q e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-radialExteriorPolynomialFunction P t=
      (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ z, circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < 2*(j : ℝ) →
        ∀ t, AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam, circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < 2*(j : ℝ) →
        ∀ t, 0 ≤ t → HasDerivAt (Y lam)
          (circularLeadingField t (Y lam t)+
            circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1,0),(c.2,0)))) ∧
      (∀ lam, ∃ v : CircularTailSpace, ∀ t,
        Y lam t=circularPolynomialJet
          (spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j) t+
          circularUnweight (2*(j : ℝ)) v t) := by
  let κ : ℝ := 2*(j : ℝ)
  have hκ : 0 < κ := by dsimp [κ] <;> positivity
  obtain ⟨A,B,hAB⟩ := exists_bounded_normalized_coefficients m κ q (boundedRadialPolynomial P) e (by
    intro t ht
    simpa only [boundedRadialPolynomial_nonneg P t ht] using hqe t ht)
  let r := spectralAnalyticTailData νp νm η m P c j A B
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let U := fun lam => spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j
  let Y := fun lam t => circularPolynomialJet (U lam) t+circularUnweight κ (v lam) t
  refine ⟨Y,?_,?_,?_,?_⟩
  · intro z hz t
    have hp : AnalyticAt ℂ (fun lam : ℂ => νp-2*lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hn : AnalyticAt ℂ (fun lam : ℂ => νm-2*lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hv : AnalyticAt ℂ v z := circularResolvedCorrection_analyticAt κ hκ
      νp νm η m hm q r z (spectralAnalyticTailData_analyticAt νp νm η m P c j A B z) hz
    exact (spectralPolynomialJet_analyticAt _ _ η m P c j z t hp hn).add
      (circularUnweight_analyticAt κ t v z hv)
  · intro lam hlam t ht
    apply circularPolynomial_corrected (νp-2*lam) (νm-2*lam) η m P (U lam)
      (circularUnweight κ (v lam)) (q t) t
    have hd := circularResolvedCorrection_hasDerivAt κ hκ νp νm η m hm q r lam hlam t
    have hu := circularUnweight_hasDerivAt κ t (νp-2*lam) (νm-2*lam) η m (q t)
      (v lam) (circularTailEvaluation (r lam) t) hd
    have hr := spectralAnalyticTailData_normalized νp νm η m P c j A B q hAB lam t ht
    change Real.exp (-κ*t) • circularTailEvaluation (r lam) t=_ at hr
    simpa only [hr,add_sub_assoc] using hu
  · intro lam
    have hc := spectralOutgoingPolynomial_constant (νp-2*lam) (νm-2*lam) η m P c j
    have hlim := (circularPolynomialJet_tendsto (U lam)).add (circularUnweight_tendsto κ hκ (v lam))
    simpa only [U,hc.1,hc.2,add_zero] using hlim
  · intro lam
    exact ⟨v lam,fun _ => rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicAllOrders
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local holomorphy of the single outgoing solution realizing all asymptotic orders. -/

open Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_holomorphic_circular_allOrders (ν νp νm η b : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (c : ℂ × ℂ) (q : ℝ →ᵇ ℂ)
    (hP : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ e : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      q t-radialExteriorPolynomialFunction (radialExteriorExpansion ν n b j) t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ lam t, 0 ≤ t → HasDerivAt (Y lam)
        (circularLeadingField t (Y lam t)+
          circularBoundedField (νp-2*lam) (νm-2*lam) η n (q t) (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1,0),(c.2,0)))) ∧
      (∀ z t, 0 ≤ t → AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam J, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
        Y lam t=circularPolynomialJet
          (spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η n
            (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t) := by
  choose Y hY hlim hE using fun lam =>
    exists_circular_allOrders ν (νp-2*lam) (νm-2*lam) η b n hn c q hP
  refine ⟨Y,hY,hlim,?_,hE⟩
  intro z t ht
  let C := circularFieldBound (νp-2*z) (νm-2*z) η n ‖q‖
  have hC : 0 ≤ C := circularFieldBound_nonneg _ _ _ _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  obtain ⟨j,hNj,e,he⟩ := hP N
  have hNj' : (N : ℝ) ≤ j := by exact_mod_cast hNj
  have hj : 0 < j := by
    have hj' : (0 : ℝ) < j := by linarith
    exact_mod_cast hj'
  have hgap : C < 2*(j : ℝ) := by linarith
  obtain ⟨W,hWa,hWd,_hWlim,hWe⟩ := exists_holomorphic_circular_outgoing
    νp νm η n hn (radialExteriorExpansion ν n b j) c j hj q e he
  apply (hWa z hgap t).congr
  have hcont : Continuous (fun lam : ℂ => circularFieldBound (νp-2*lam) (νm-2*lam) η n ‖q‖) := by
    unfold circularFieldBound
    fun_prop
  have hevent : ∀ᶠ lam in nhds z,
      circularFieldBound (νp-2*lam) (νm-2*lam) η n ‖q‖ < 2*(j : ℝ) :=
    hcont.continuousAt.eventually (gt_mem_nhds hgap)
  filter_upwards [hevent] with lam hlam
  obtain ⟨k,hjk,w,hw⟩ := hE lam j
  obtain ⟨v,hv⟩ := hWe lam
  have hsame := circular_outgoing_orders_unique ν (νp-2*lam) (νm-2*lam) η b n hn
    c j k hjk v w ‖q‖ 0 q (W lam) (Y lam)
    (fun s _ => q.norm_coe_le_norm s) (hWd lam hlam) (hY lam)
    (fun s _ => hv s) hw hlam
  exact hsame t (by simpa only [max_self] using ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCanonicalOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Applying the all-order slow-column construction to the canonical nonlinear profile. -/

open Polynomial Filter Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem canonical_circular_expansion_data (ν b : ℂ) (n : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν n b L) (hb : b ≠ 0) :
    ∃ q : ℝ →ᵇ ℂ,
      (∀ t, 0 ≤ t → q t=(radialExteriorCanonical ν n b L t).1) ∧
      ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ e : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
        q t-radialExteriorPolynomialFunction (radialExteriorExpansion ν n b j) t=
          (Real.exp (-(2*(j : ℝ))*t) : ℂ)*e t := by
  obtain ⟨hqcont,hqexp,_⟩ := radialExteriorCanonical_spec hX
  obtain ⟨q,hq⟩ := continuous_tendsto_halfLine_bounded
    (fun t => (radialExteriorCanonical ν n b L t).1) hqcont.fst b hqexp.tendsto.fst_nhds
  refine ⟨q,hq,?_⟩
  intro J
  obtain ⟨j,hJj,v,T,hv⟩ := radialExteriorCanonical_allOrders ν b n L hX hb J
  let P := radialExteriorExpansion ν n b j
  let κ : ℝ := 2*(j : ℝ)
  let f : ℝ → ℂ := fun t => (Real.exp (κ*t) : ℂ)*
    (q t-radialExteriorPolynomialFunction P t)
  have hf : Continuous f := by
    dsimp [f,radialExteriorPolynomialFunction]
    fun_prop
  have hef : ∀ᶠ t in atTop, ‖f t‖ ≤ ‖v‖ := by
    filter_upwards [eventually_ge_atTop (max T 0)] with t ht
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have he := congrArg Prod.fst (hv t htT)
    simp only [radialPolynomialJet,Prod.fst_add,radialExteriorUnweight,
      Prod.smul_fst,Complex.real_smul] at he
    have hexp : (Real.exp (κ*t) : ℂ)*(Real.exp (-κ*t) : ℂ)=1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add]
      simp
    have heq : f t=(v t).1 := by
      dsimp [f]
      rw [hq t ht0,he]
      change (Real.exp (κ*t) : ℂ)*
        ((radialExteriorPolynomialFunction P t+(Real.exp (-κ*t) : ℂ)*(v t).1)-
          radialExteriorPolynomialFunction P t)=(v t).1
      rw [add_sub_cancel_left,← mul_assoc,hexp,one_mul]
    rw [heq]
    exact (norm_fst_le (v t)).trans (v.norm_coe_le_norm t)
  obtain ⟨e,he⟩ := exists_bounded_extension_nonneg f hf ⟨‖v‖,hef⟩
  refine ⟨j,hJj,e,?_⟩
  intro t ht
  rw [he t ht]
  change q t-radialExteriorPolynomialFunction P t=
    (Real.exp (-κ*t) : ℂ)*((Real.exp (κ*t) : ℂ)*
      (q t-radialExteriorPolynomialFunction P t))
  have hexp : (Real.exp (-κ*t) : ℂ)*(Real.exp (κ*t) : ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    simp
  rw [← mul_assoc,hexp,one_mul]

theorem canonical_holomorphic_circular_allOrders (ν νp νm η b : ℂ)
    (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hX : HasRadialExterior ν n b L) (hb : b ≠ 0)
    (c : ℂ × ℂ) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ lam t, 0 ≤ t → HasDerivAt (Y lam)
        (circularLeadingField t (Y lam t)+circularBoundedField (νp-2*lam) (νm-2*lam) η n
          (radialExteriorCanonical ν n b L t).1 (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1,0),(c.2,0)))) ∧
      (∀ z t, 0 ≤ t → AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam J, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
        Y lam t=circularPolynomialJet
          (spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η n
            (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t) := by
  obtain ⟨q,hq,hP⟩ := canonical_circular_expansion_data ν b n L hX hb
  obtain ⟨Y,hY,hlim,ha,he⟩ := exists_holomorphic_circular_allOrders ν νp νm η b n hn c q hP
  refine ⟨Y,?_,hlim,ha,he⟩
  intro lam t ht
  simpa only [hq t ht] using hY lam t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiated bounds for the constructed outgoing spectral columns -/

open Set Filter Topology Polynomial
open scoped ContDiff

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneous_circular_positive_derivatives
    (ν νp νm eta : ℂ) (m : ℕ) (q : ℝ → ℂ × ℂ) (Y : ℝ → V₄)
    (L U M : ℝ) (hM : 0 ≤ M)
    (hq : ∀ t, L < t → HasDerivAt q (radialExteriorODEField ν m t (q t)) t)
    (hY : ∀ t, L < t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (q t).1 (Y t)) t)
    (hbq : ∀ t, U ≤ t → ‖q t‖ ≤ M) (hbY : ∀ t, U ≤ t → ‖Y t‖ ≤ M)
    (P : ℕ → ℂ[X] × ℂ[X])
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Y t = circularPolynomialJet (P j) t + circularUnweight (2 * (j : ℝ)) v t) :
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).1.1) t‖ ≤ A * Real.exp (-2 * t)) ∧
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).2.1) t‖ ≤ A * Real.exp (-2 * t)) := by
  have hs := homogeneousSpectral_solution_contDiffOn ν νp νm eta m q Y L hq hY
  have hg (i : Fin 6) (k : ℕ) : ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ t, T ≤ t → ‖iteratedDeriv k (fun s => homogeneousSpectralState q Y s i) t‖ ≤
        B * Real.exp (C * t) := by
    obtain ⟨C, B, T, hC, hB, _hT, hb⟩ :=
      homogeneousSpectral_derivatives_exponential_bound ν νp νm eta m q Y L U M
        hM hq hY hbq hbY i k
    exact ⟨C, B, T, hC, hB, hb⟩
  have hap : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖(Y t).1.1 - radialExteriorPolynomialFunction (P j).1 t‖ ≤
        A * Real.exp (-(2 * (j : ℝ)) * t) := by
    intro J
    obtain ⟨j, hj, v, hv⟩ := happrox J
    refine ⟨j, hj, ‖v‖, 0, norm_nonneg _, ?_⟩
    intro t ht
    have he : (Y t).1.1 - radialExteriorPolynomialFunction (P j).1 t =
        (circularUnweight (2 * (j : ℝ)) v t).1.1 := by
      rw [hv t ht]
      simp only [circularPolynomialJet, Prod.fst_add, add_sub_cancel_left]
    rw [he]
    exact (norm_fst_le _).trans ((norm_fst_le _).trans
      ((circularUnweight_norm (2 * (j : ℝ)) t v).trans_eq (mul_comm _ _)))
  have ham : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ A T : ℝ, 0 ≤ A ∧
      ∀ t, T ≤ t → ‖(Y t).2.1 - radialExteriorPolynomialFunction (P j).2 t‖ ≤
        A * Real.exp (-(2 * (j : ℝ)) * t) := by
    intro J
    obtain ⟨j, hj, v, hv⟩ := happrox J
    refine ⟨j, hj, ‖v‖, 0, norm_nonneg _, ?_⟩
    intro t ht
    have he : (Y t).2.1 - radialExteriorPolynomialFunction (P j).2 t =
        (circularUnweight (2 * (j : ℝ)) v t).2.1 := by
      rw [hv t ht]
      simp only [circularPolynomialJet, Prod.snd_add, Prod.fst_add, add_sub_cancel_left]
    rw [he]
    exact (norm_fst_le _).trans ((norm_snd_le _).trans
      ((circularUnweight_norm (2 * (j : ℝ)) t v).trans_eq (mul_comm _ _)))
  constructor
  · intro k hk
    apply radial_arbitrary_approximation_positive_derivative_decay
      (fun s => (Y s).1.1) (fun j => (P j).1) L hs.fst.fst _ hap k hk
    intro j
    simpa only [homogeneousSpectralState_two] using hg 2 j
  · intro k hk
    apply radial_arbitrary_approximation_positive_derivative_decay
      (fun s => (Y s).2.1) (fun j => (P j).2) L hs.snd.fst _ ham k hk
    intro j
    simpa only [homogeneousSpectralState_four] using hg 4 j

theorem homogeneous_canonical_circular_positive_derivatives
    (ν νp νm eta b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (Y : ℝ → V₄) (c : ℂ × ℂ)
    (hY : ∀ t, 0 ≤ t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Y t)) t)
    (hlim : Tendsto Y atTop (𝓝 ((c.1, 0), (c.2, 0))))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Y t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) c j) t +
          circularUnweight (2 * (j : ℝ)) v t) :
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).1.1) t‖ ≤ A * Real.exp (-2 * t)) ∧
    (∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k (fun s => (Y s).2.1) t‖ ≤ A * Real.exp (-2 * t)) := by
  let M := max (‖(b, (0 : ℂ))‖ + 1) (‖((c.1, (0 : ℂ)), (c.2, (0 : ℂ)))‖ + 1)
  obtain ⟨Uq, hUq⟩ := eventually_atTop.mp
    ((radialExteriorCanonical_spec hX).2.1.tendsto.norm.eventually
      (gt_mem_nhds (show ‖(b, (0 : ℂ))‖ < ‖(b, (0 : ℂ))‖ + 1 by linarith)))
  obtain ⟨UY, hUY⟩ := eventually_atTop.mp
    (hlim.norm.eventually (gt_mem_nhds
      (show ‖((c.1, (0 : ℂ)), (c.2, (0 : ℂ)))‖ <
        ‖((c.1, (0 : ℂ)), (c.2, (0 : ℂ)))‖ + 1 by linarith)))
  apply homogeneous_circular_positive_derivatives ν νp νm eta m
    (radialExteriorCanonical ν m b L) Y (max L 0) (max Uq UY) M
    (le_trans (by positivity : 0 ≤ ‖(b, (0 : ℂ))‖ + 1) (le_max_left _ _))
    _ _ _ _ _ happrox
  · intro t ht
    exact ((radialExteriorCanonical_spec hX).2.2 t
      ((le_max_left L 0).trans ht.le)).2
  · intro t ht
    exact hY t ((le_max_right L 0).trans ht.le)
  · intro t ht
    exact (hUq t ((le_max_left Uq UY).trans ht)).le.trans (le_max_left _ _)
  · intro t ht
    exact (hUY t ((le_max_right Uq UY).trans ht)).le.trans (le_max_right _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingLogJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Normalized falling-Euler derivatives of the outgoing columns

Factoring the exact physical exponential leaves only a finite recurrence
in the bounded normalized jets. This is the value-row estimate needed in
the transverse-defect argument.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem HasLogJetBound.of_tendsto_positive_decay
    (f : ℝ → ℂ) (L : ℝ) (c : ℂ) (hf : ContDiffOn ℝ ∞ f (Ioi L))
    (hlim : Tendsto f atTop (𝓝 c))
    (hb : ∀ k : ℕ, 0 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop,
      ‖iteratedDeriv k f t‖ ≤ A * Real.exp (-2 * t)) : HasLogJetBound 0 f := by
  refine ⟨⟨L, hf⟩, ?_⟩
  intro k
  cases k with
  | zero =>
      refine ⟨‖c‖ + 1, by positivity, ?_⟩
      simpa only [iteratedDeriv_zero, zero_mul, Real.exp_zero, mul_one] using
        (hlim.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))).mono
          (fun _ h => h.le)
  | succ k =>
      obtain ⟨A, hA, hbound⟩ := hb (k + 1) (by omega)
      refine ⟨A, hA, ?_⟩
      filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
      simpa only [zero_mul, Real.exp_zero, mul_one] using ht.trans
        (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by linarith)))

theorem homogeneous_canonical_circular_value_logJets
    (ν νp νm eta b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (Y : ℝ → V₄) (c : V)
    (hY : ∀ t, 0 ≤ t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Y t)) t)
    (hlim : Tendsto Y atTop (𝓝 ((c.1, 0), (c.2, 0))))
    (happrox : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Y t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) c j) t +
          circularUnweight (2 * (j : ℝ)) v t) :
    HasLogJetBound 0 (fun t => (Y t).1.1) ∧
      HasLogJetBound 0 (fun t => (Y t).2.1) := by
  have hs := homogeneousSpectral_solution_contDiffOn ν νp νm eta m
    (radialExteriorCanonical ν m b L) Y (max L 0)
    (fun t ht => ((radialExteriorCanonical_spec hX).2.2 t
      ((le_max_left L 0).trans ht.le)).2)
    (fun t ht => hY t ((le_max_right L 0).trans ht.le))
  obtain ⟨hp, hm⟩ := homogeneous_canonical_circular_positive_derivatives
    ν νp νm eta b m L hX Y c hY hlim happrox
  exact ⟨HasLogJetBound.of_tendsto_positive_decay _ _ c.1 hs.fst.fst
      hlim.fst_nhds.fst_nhds hp,
    HasLogJetBound.of_tendsto_positive_decay _ _ c.2 hs.snd.fst
      hlim.snd_nhds.fst_nhds hm⟩

theorem homogeneousNormalizedEuler_smooth (ν : ℂ) (f : ℝ → ℂ) (L : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi L)) (n : ℕ) :
    ContDiffOn ℝ ∞ (homogeneousNormalizedEuler ν f n) (Ioi L) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact (ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).add (contDiffOn_const.mul ih)

theorem homogeneousNormalizedEuler_bound (ν : ℂ) (f : ℝ → ℂ)
    (hf : HasLogJetBound 0 f) (n : ℕ) :
    HasLogJetBound 0 (homogeneousNormalizedEuler ν f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.deriv.add (ih.const_mul _)

theorem homogeneousEulerDeriv_normalized (νp νm : ℂ) (f g : ℝ → ℂ) (L : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Ioi L)) (hg : ContDiffOn ℝ ∞ g (Ioi L)) (n : ℕ) :
    ∀ t, L < t →
      homogeneousEulerDeriv
        (fun s => (Complex.exp (νp * (s : ℂ)) * f s,
          Complex.exp (νm * (s : ℂ)) * g s)) n t =
        (Complex.exp (νp * (t : ℂ)) * homogeneousNormalizedEuler νp f n t,
          Complex.exp (νm * (t : ℂ)) * homogeneousNormalizedEuler νm g n t) := by
  induction n with
  | zero => intro t ht; rfl
  | succ n ih =>
      intro t ht
      let fp := homogeneousNormalizedEuler νp f n
      let fm := homogeneousNormalizedEuler νm g n
      have hfp : HasDerivAt fp (deriv fp t) t :=
        (((homogeneousNormalizedEuler_smooth νp f L hf n) t ht).contDiffAt
          (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hfm : HasDerivAt fm (deriv fm t) t :=
        (((homogeneousNormalizedEuler_smooth νm g L hg n) t ht).contDiffAt
          (Ioi_mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hp := ((hasDerivAt_id t).ofReal_comp.const_mul νp).cexp
      have hm := ((hasDerivAt_id t).ofReal_comp.const_mul νm).cexp
      simp only [id_eq, Complex.ofReal_one, mul_one] at hp hm
      have hEq : homogeneousEulerDeriv
          (fun s => (Complex.exp (νp * (s : ℂ)) * f s,
            Complex.exp (νm * (s : ℂ)) * g s)) n =ᶠ[𝓝 t]
          (fun s => (Complex.exp (νp * (s : ℂ)) * fp s,
            Complex.exp (νm * (s : ℂ)) * fm s)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih s hs
      have hd := ((hp.mul hfp).prodMk (hm.mul hfm)).congr_of_eventuallyEq hEq
      change deriv (homogeneousEulerDeriv _ n) t - (n : ℝ) •
        homogeneousEulerDeriv _ n t = _
      rw [hd.deriv, ih t ht]
      apply Prod.ext
      all_goals
        simp only [homogeneousNormalizedEuler, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, Complex.real_smul, fp, fm]
        push_cast
        ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialRiccati
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Riccati identity of the actual outgoing columns

No inverse derivative formula is assumed. Differentiate `A Φ = Φ'`,
then use invertibility of the two value columns to obtain the Riccati
equation from their original second-order ODE.
-/

open Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousTwoColumns_hasDerivAt (u v : ℝ → V) (u' v' : V) (r : ℝ)
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun t => spectralTwoColumns (u t) (v t))
      (spectralTwoColumns u' v') r := by
  have hp := ((ContinuousLinearMap.smulRightL ℂ V V
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hu
  have hm := ((ContinuousLinearMap.smulRightL ℂ V V
    (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hv
  exact hp.add hm

theorem homogeneousValueInverse_differentiableAt (u v : ℝ → V) (u' v' : V) (r : ℝ)
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r)
    (hd : spectralValueDet (u r) (v r) ≠ 0) :
    DifferentiableAt ℝ (fun t => spectralValueInverse (u t) (v t)) r := by
  have hdet : HasDerivAt (fun t => spectralValueDet (u t) (v t))
      (u'.1 * (v r).2 + (u r).1 * v'.2 -
        (u'.2 * (v r).1 + (u r).2 * v'.1)) r := by
    exact ((homogeneousPair_fst_hasDerivAt hu).mul (homogeneousPair_snd_hasDerivAt hv)).sub
      ((homogeneousPair_snd_hasDerivAt hu).mul (homogeneousPair_fst_hasDerivAt hv))
  have hadj := homogeneousTwoColumns_hasDerivAt
    (fun t => ((v t).2, -(u t).2)) (fun t => (-(v t).1, (u t).1))
    (v'.2, -u'.2) (-v'.1, u'.1) r
    ((homogeneousPair_snd_hasDerivAt hv).prodMk (homogeneousPair_snd_hasDerivAt hu).neg)
    ((homogeneousPair_fst_hasDerivAt hv).neg.prodMk (homogeneousPair_fst_hasDerivAt hu))
  exact ((hdet.inv hd).smul hadj).differentiableAt

theorem homogeneousTwoColumns_surjective (u v : V)
    (hd : spectralValueDet u v ≠ 0) : Function.Surjective (spectralTwoColumns u v) := by
  apply LinearMap.surjective_of_injective (f := (spectralTwoColumns u v).toLinearMap)
  exact (show Function.LeftInverse (spectralValueInverse u v) (spectralTwoColumns u v) from
    fun z => spectralValueInverse_apply_columns u v z hd).injective

theorem homogeneousRadialRiccati_from_columns
    (B C : End) (u v du dv : ℝ → V) (r : ℝ)
    (hu : HasDerivAt u (du r) r) (hv : HasDerivAt v (dv r) r)
    (hdu : HasDerivAt du (-B (du r) - C (u r)) r)
    (hdv : HasDerivAt dv (-B (dv r) - C (v r)) r)
    (hd : spectralValueDet (u r) (v r) ≠ 0) :
    let A := fun t => spectralRobinOperator (u t) (v t) (du t) (dv t)
    HasDerivAt A (-B * A r - C - A r * A r) r := by
  intro A
  let F := fun t => spectralTwoColumns (u t) (v t)
  let D := fun t => spectralTwoColumns (du t) (dv t)
  have hF : HasDerivAt F (D r) r := homogeneousTwoColumns_hasDerivAt u v _ _ r hu hv
  have hD : HasDerivAt D (-B * D r - C * F r) r := by
    apply (homogeneousTwoColumns_hasDerivAt du dv _ _ r hdu hdv).congr_deriv
    apply ContinuousLinearMap.ext
    intro z
    simp only [D, F, spectralTwoColumns_apply, sub_apply, neg_apply, mul_apply_eq_comp,
      map_add, map_smul, smul_sub, smul_neg]
    abel
  have hA : DifferentiableAt ℝ A r := by
    have hi := homogeneousValueInverse_differentiableAt u v _ _ r hu hv hd
    change DifferentiableAt ℝ (fun t => D t * spectralValueInverse (u t) (v t)) r
    exact hD.differentiableAt.mul hi
  have hdetc : ContinuousAt (fun t => spectralValueDet (u t) (v t)) r :=
    (hu.continuousAt.fst.mul hv.continuousAt.snd).sub
      (hu.continuousAt.snd.mul hv.continuousAt.fst)
  have hAD : (fun t => A t * F t) =ᶠ[𝓝 r] D := by
    filter_upwards [hdetc.eventually (eventually_ne_nhds hd)] with t ht
    apply ContinuousLinearMap.ext
    intro z
    exact spectralRobinOperator_columns (u t) (v t) (du t) (dv t) z ht
  have hder : deriv A r * F r + A r * D r = -B * D r - C * F r :=
    (hA.hasDerivAt.mul hF).unique (hD.congr_of_eventuallyEq hAD)
  have hArF : A r * F r = D r := hAD.self_of_nhds
  have hR : deriv A r = -B * A r - C - A r * A r := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := homogeneousTwoColumns_surjective (u r) (v r) hd x
    have hz := congrArg (fun L : End => L z) hder
    have hzD := congrArg (fun L : End => L z) hArF
    simp only [mul_apply_eq_comp] at hzD
    change A r (F r z) = D r z at hzD
    simp only [add_apply, sub_apply, neg_apply, mul_apply_eq_comp] at hz ⊢
    change deriv A r (F r z) + A r (D r z) = -B (D r z) - C (F r z) at hz
    rw [← hzD] at hz
    exact (eq_sub_iff_add_eq).mpr hz
  exact hA.hasDerivAt.congr_deriv hR

theorem homogeneousRadialDefect_from_columns
    (B C : End) (u v du dv U V' : ℝ → V) (r : ℝ)
    (hu : HasDerivAt u (du r) r) (hv : HasDerivAt v (dv r) r)
    (hdu : HasDerivAt du (-B (du r) - C (u r)) r)
    (hdv : HasDerivAt dv (-B (dv r) - C (v r)) r)
    (hd : spectralValueDet (u r) (v r) ≠ 0)
    (hU : HasDerivAt U (V' r) r) (hV : HasDerivAt V' (-B (V' r) - C (U r)) r) :
    let A := fun t => spectralRobinOperator (u t) (v t) (du t) (dv t)
    HasDerivAt (homogeneousRadialDefect A U V')
      (-(B + A r) (homogeneousRadialDefect A U V' r)) r := by
  intro A
  exact homogeneousRadialDefect_hasDerivAt B C A U V' r hU hV
    (homogeneousRadialRiccati_from_columns B C u v du dv r hu hv hdu hdv hd)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinPlane
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Robin condition is precisely the two-column outgoing plane whenever
the value columns are invertible. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralTwoColumns_apply_inverse (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralTwoColumns u v (spectralValueInverse u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*a+((a*d-c*b)⁻¹*(x*(-c)+y*a))*b=x
    field_simp [h]
    ring
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*c+((a*d-c*b)⁻¹*(x*(-c)+y*a))*d=y
    field_simp [h]
    ring

theorem spectralJetRobin_plane (U V W : E₄)
    (h : spectralValueDet (spectralPhysicalValueMap U) (spectralPhysicalValueMap V) ≠ 0) :
    spectralPhysicalDerivativeMap W=spectralJetRobin U V (spectralPhysicalValueMap W) ↔
      ∃ c : ℂ × ℂ, W=c.1 • U+c.2 • V := by
  constructor
  · intro hW
    let c := spectralValueInverse (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
      (spectralPhysicalValueMap W)
    have hv : spectralPhysicalValueMap (c.1 • U+c.2 • V)=spectralPhysicalValueMap W := by
      rw [map_add,map_smul,map_smul]
      exact spectralTwoColumns_apply_inverse _ _ _ h
    have hd : spectralPhysicalDerivativeMap (c.1 • U+c.2 • V)=spectralPhysicalDerivativeMap W := by
      rw [map_add,map_smul,map_smul,hW]
      rfl
    change ((c.1 • U+c.2 • V).1.1,(c.1 • U+c.2 • V).2.1)=(W.1.1,W.2.1) at hv
    change ((c.1 • U+c.2 • V).1.2,(c.1 • U+c.2 • V).2.2)=(W.1.2,W.2.2) at hd
    have h11 := congrArg (fun x : ℂ × ℂ => x.1) hv.symm
    have h12 := congrArg (fun x : ℂ × ℂ => x.1) hd.symm
    have h21 := congrArg (fun x : ℂ × ℂ => x.2) hv.symm
    have h22 := congrArg (fun x : ℂ × ℂ => x.2) hd.symm
    exact ⟨c,Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)⟩
  · rintro ⟨c,rfl⟩
    change spectralPhysicalDerivativeMap (c.1 • U+c.2 • V)=
      spectralRobinOperator (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
        (spectralPhysicalDerivativeMap U) (spectralPhysicalDerivativeMap V)
        (spectralPhysicalValueMap (c.1 • U+c.2 • V))
    convert (spectralRobinOperator_columns (spectralPhysicalValueMap U)
      (spectralPhysicalValueMap V) (spectralPhysicalDerivativeMap U)
      (spectralPhysicalDerivativeMap V) c h).symm using 1 <;>
      simp only [spectralTwoColumns_apply,map_add,map_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded normalized inverse for the actual outgoing value matrix

The two physical channel factors have the same modulus. Consequently
conjugation by their diagonal does not enlarge an operator norm. No
derivative of the inverse matrix is used in the high-derivative estimate.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousTwoColumns_norm (u v : V) :
    ‖spectralTwoColumns u v‖ ≤ ‖u‖ + ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [spectralTwoColumns_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  calc
    _ ≤ ‖w‖ * ‖u‖ + ‖w‖ * ‖v‖ := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le w) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le w) (norm_nonneg _))
    _ = _ := by ring

theorem homogeneousDiagonal_apply (a b : ℂ) (w : V) :
    homogeneousDiagonal a b w = (a * w.1, b * w.2) := by
  apply Prod.ext <;>
    simp only [homogeneousDiagonal, spectralTwoColumns_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add, mul_comm]

theorem homogeneousDiagonal_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (w : V) :
    ‖homogeneousDiagonal a b w‖ = ρ * ‖w‖ := by
  rw [homogeneousDiagonal_apply]
  simp only [Prod.norm_def, norm_mul, ha, hb]
  exact (mul_max_of_nonneg _ _ hρ).symm

theorem homogeneousDiagonal_inv_apply (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (w : V) :
    homogeneousDiagonal a⁻¹ b⁻¹ (homogeneousDiagonal a b w) = w := by
  simp only [homogeneousDiagonal_apply, ← mul_assoc, inv_mul_cancel₀ ha,
    inv_mul_cancel₀ hb, one_mul, Prod.mk.eta]

theorem homogeneousDiagonal_columns (a b : ℂ) (u v : V) :
    spectralTwoColumns (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) =
      homogeneousDiagonal a b * spectralTwoColumns u v := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [spectralTwoColumns_apply, mul_apply_eq_comp, map_add, map_smul]

theorem homogeneousDiagonal_det (a b : ℂ) (u v : V) :
    spectralValueDet (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) =
      a * b * spectralValueDet u v := by
  simp only [homogeneousDiagonal_apply, spectralValueDet]
  ring

theorem homogeneousDiagonal_valueInverse (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (u v : V) (hd : spectralValueDet u v ≠ 0) :
    spectralValueInverse (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) =
      spectralValueInverse u v * homogeneousDiagonal a⁻¹ b⁻¹ := by
  have hdet : spectralValueDet (homogeneousDiagonal a b u)
      (homogeneousDiagonal a b v) ≠ 0 := by
    rw [homogeneousDiagonal_det]
    exact mul_ne_zero (mul_ne_zero ha hb) hd
  apply ContinuousLinearMap.ext
  intro w
  let z := spectralValueInverse (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) w
  have hz : homogeneousDiagonal a b (spectralTwoColumns u v z) = w := by
    rw [← mul_apply_eq_comp, ← homogeneousDiagonal_columns]
    exact spectralTwoColumns_apply_inverse _ _ w hdet
  have h := congrArg (homogeneousDiagonal a⁻¹ b⁻¹) hz
  rw [homogeneousDiagonal_inv_apply a b ha hb] at h
  change z = spectralValueInverse u v (homogeneousDiagonal a⁻¹ b⁻¹ w)
  rw [← h, spectralValueInverse_apply_columns u v z hd]

theorem homogeneousDiagonal_conjugate_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (M : End) :
    ‖homogeneousDiagonal a b * M * homogeneousDiagonal a⁻¹ b⁻¹‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro w
  have hia : ‖a⁻¹‖ = ρ⁻¹ := by rw [norm_inv, ha]
  have hib : ‖b⁻¹‖ = ρ⁻¹ := by rw [norm_inv, hb]
  simp only [mul_apply_eq_comp]
  rw [homogeneousDiagonal_norm a b ρ hρ.le ha hb]
  calc
    _ ≤ ρ * (‖M‖ * ‖homogeneousDiagonal a⁻¹ b⁻¹ w‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm _) hρ.le
    _ = ‖M‖ * ‖w‖ := by
      rw [homogeneousDiagonal_norm a⁻¹ b⁻¹ ρ⁻¹ (inv_nonneg.mpr hρ.le) hia hib]
      field_simp

theorem homogeneousDiagonal_remainder_norm (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (u v p q : V)
    (hd : spectralValueDet u v ≠ 0) :
    ‖spectralTwoColumns (homogeneousDiagonal a b p) (homogeneousDiagonal a b q) *
      spectralValueInverse (homogeneousDiagonal a b u) (homogeneousDiagonal a b v)‖ ≤
      ‖spectralTwoColumns p q‖ * ‖spectralValueInverse u v‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hρ)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hb.symm ▸ hρ)
  rw [homogeneousDiagonal_columns,
    homogeneousDiagonal_valueInverse a b ha0 hb0 u v hd]
  calc
    _ = ‖homogeneousDiagonal a b *
        (spectralTwoColumns p q * spectralValueInverse u v) *
          homogeneousDiagonal a⁻¹ b⁻¹‖ := by simp only [mul_assoc]
    _ ≤ ‖spectralTwoColumns p q * spectralValueInverse u v‖ :=
      homogeneousDiagonal_conjugate_norm a b ρ hρ ha hb _
    _ ≤ _ := norm_mul_le _ _

theorem homogeneousDiagonal_commute (a b c d : ℂ) :
    Commute (homogeneousDiagonal a b) (homogeneousDiagonal c d) := by
  change homogeneousDiagonal a b * homogeneousDiagonal c d =
    homogeneousDiagonal c d * homogeneousDiagonal a b
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp only [mul_apply_eq_comp, homogeneousDiagonal_apply]
  all_goals ring

theorem homogeneousDiagonal_robin_difference (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (u v du dv : V) (hd : spectralValueDet u v ≠ 0) (K : End)
    (hK : Commute K (homogeneousDiagonal a b)) :
    spectralRobinOperator (homogeneousDiagonal a b u) (homogeneousDiagonal a b v)
        (homogeneousDiagonal a b (K u + du)) (homogeneousDiagonal a b (K v + dv)) - K =
      homogeneousDiagonal a b * (spectralTwoColumns du dv * spectralValueInverse u v) *
        homogeneousDiagonal a⁻¹ b⁻¹ := by
  have hdet : spectralValueDet (homogeneousDiagonal a b u)
      (homogeneousDiagonal a b v) ≠ 0 := by
    rw [homogeneousDiagonal_det]
    exact mul_ne_zero (mul_ne_zero ha hb) hd
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := homogeneousTwoColumns_surjective
    (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) hdet x
  have hz : spectralTwoColumns (homogeneousDiagonal a b u) (homogeneousDiagonal a b v) z =
      homogeneousDiagonal a b (spectralTwoColumns u v z) := by
    rw [homogeneousDiagonal_columns, mul_apply_eq_comp]
  rw [sub_apply, spectralRobinOperator_columns _ _ _ _ z hdet, hz]
  change spectralTwoColumns (homogeneousDiagonal a b (K u + du))
      (homogeneousDiagonal a b (K v + dv)) z - K (homogeneousDiagonal a b (spectralTwoColumns u v z)) =
    homogeneousDiagonal a b (spectralTwoColumns du dv (spectralValueInverse u v
      (homogeneousDiagonal a⁻¹ b⁻¹ (homogeneousDiagonal a b (spectralTwoColumns u v z)))))
  rw [homogeneousDiagonal_inv_apply a b ha hb, spectralValueInverse_apply_columns u v z hd]
  have hcomm := congrArg (fun M : End => M (spectralTwoColumns u v z)) hK.eq
  simp only [mul_apply_eq_comp] at hcomm
  rw [hcomm]
  simp only [spectralTwoColumns_apply, map_add, map_smul, smul_add]
  abel

theorem homogeneousDiagonal_robin_bound (a b : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (u v du dv : V)
    (hd : spectralValueDet u v ≠ 0) (K : End)
    (hK : Commute K (homogeneousDiagonal a b)) :
    ‖spectralRobinOperator (homogeneousDiagonal a b u) (homogeneousDiagonal a b v)
        (homogeneousDiagonal a b (K u + du)) (homogeneousDiagonal a b (K v + dv)) - K‖ ≤
      (‖du‖ + ‖dv‖) * ‖spectralValueInverse u v‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hρ)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hb.symm ▸ hρ)
  rw [homogeneousDiagonal_robin_difference a b ha0 hb0 u v du dv hd K hK]
  exact (homogeneousDiagonal_conjugate_norm a b ρ hρ ha hb _).trans
    ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (homogeneousTwoColumns_norm du dv) (norm_nonneg _)))

theorem homogeneousValueInverse_tendsto {α : Type*} {l : Filter α}
    (u v : α → V) (u₀ v₀ : V)
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (hd : spectralValueDet u₀ v₀ ≠ 0) :
    Tendsto (fun t => spectralValueInverse (u t) (v t)) l
      (𝓝 (spectralValueInverse u₀ v₀)) := by
  have hcol :=
    (((ContinuousLinearMap.smulRightL ℂ V V (ContinuousLinearMap.fst ℂ ℂ ℂ)).continuous.continuousAt.tendsto).comp
      (hv.snd_nhds.prodMk_nhds hu.snd_nhds.neg)).add
    (((ContinuousLinearMap.smulRightL ℂ V V (ContinuousLinearMap.snd ℂ ℂ ℂ)).continuous.continuousAt.tendsto).comp
      (hv.fst_nhds.neg.prodMk_nhds hu.fst_nhds))
  have hdet := (hu.fst_nhds.mul hv.snd_nhds).sub (hu.snd_nhds.mul hv.fst_nhds)
  exact (hdet.inv₀ hd).smul hcol

theorem homogeneousNormalizedInverse_bound (u v : ℝ → V)
    (hu : Tendsto u atTop (𝓝 (1, 0))) (hv : Tendsto v atTop (𝓝 (0, 1))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (u t) (v t) ≠ 0 ∧ ‖spectralValueInverse (u t) (v t)‖ ≤ K := by
  have hd : spectralValueDet (1, 0) (0, 1) ≠ 0 := by norm_num [spectralValueDet]
  have hinv := homogeneousValueInverse_tendsto u v (1, 0) (0, 1) hu hv hd
  have hdet : Tendsto (fun t => spectralValueDet (u t) (v t)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [spectralValueDet, one_mul, zero_mul, sub_zero] using
      (hu.fst_nhds.mul hv.snd_nhds).sub (hu.snd_nhds.mul hv.fst_nhds)
  refine ⟨‖spectralValueInverse (1, 0) (0, 1)‖ + 1, by positivity, ?_⟩
  filter_upwards [hdet.eventually (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)),
    hinv.norm.eventually (gt_mem_nhds (show ‖spectralValueInverse (1, 0) (0, 1)‖ <
      ‖spectralValueInverse (1, 0) (0, 1)‖ + 1 by linarith))] with t ht hb
  exact ⟨ht, hb.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical derivative rows from the normalized outgoing columns

The radial powers in the value matrix and its inverse cancel. The
remaining bound depends only on the bounded normalized jets and inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

theorem homogeneousNormalizedEulerColumn_bound (νp νm : ℂ)
    (f g : ℝ → ℂ) (hf : HasLogJetBound 0 f) (hg : HasLogJetBound 0 g) (n : ℕ) :
    HasLogJetBound 0 (homogeneousNormalizedEulerColumn νp νm f g n) :=
  (homogeneousNormalizedEuler_bound νp f hf n).pair
    (homogeneousNormalizedEuler_bound νm g hg n)

theorem homogeneousPhysicalLogColumn_diagonal (νp νm : ℂ)
    (f g : ℝ → ℂ) (t : ℝ) :
    homogeneousPhysicalLogColumn νp νm f g t =
      homogeneousDiagonal (Complex.exp (νp * (t : ℂ))) (Complex.exp (νm * (t : ℂ)))
        (f t, g t) := by
  rw [homogeneousDiagonal_apply]
  rfl

theorem homogeneousPhysicalLogColumn_euler (νp νm : ℂ)
    (f g : ℝ → ℂ) (L : ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi L))
    (hg : ContDiffOn ℝ ∞ g (Ioi L)) (n : ℕ) (t : ℝ) (ht : L < t) :
    homogeneousEulerDeriv (homogeneousPhysicalLogColumn νp νm f g) n t =
      homogeneousDiagonal (Complex.exp (νp * (t : ℂ))) (Complex.exp (νm * (t : ℂ)))
        (homogeneousNormalizedEulerColumn νp νm f g n t) := by
  rw [homogeneousDiagonal_apply]
  exact homogeneousEulerDeriv_normalized νp νm f g L hf hg n t ht

theorem homogeneousOutgoingDerivativeRows_bound (νp νm : ℂ) (hν : νp.re = νm.re)
    (fp gp fm gm : ℝ → ℂ)
    (hfp : HasLogJetBound 0 fp) (hgp : HasLogJetBound 0 gp)
    (hfm : HasLogJetBound 0 fm) (hgm : HasLogJetBound 0 gm)
    (hp : Tendsto (fun t => (fp t, gp t)) atTop (𝓝 (1, 0)))
    (hm : Tendsto (fun t => (fm t, gm t)) atTop (𝓝 (0, 1))) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (homogeneousPhysicalLogColumn νp νm fp gp t)
        (homogeneousPhysicalLogColumn νp νm fm gm t) ≠ 0 ∧
      ‖spectralTwoColumns
          (homogeneousEulerDeriv (homogeneousPhysicalLogColumn νp νm fp gp) n t)
          (homogeneousEulerDeriv (homogeneousPhysicalLogColumn νp νm fm gm) n t) *
        spectralValueInverse (homogeneousPhysicalLogColumn νp νm fp gp t)
          (homogeneousPhysicalLogColumn νp νm fm gm t)‖ ≤ K := by
  obtain ⟨Lf, hLf⟩ := hfp.smooth
  obtain ⟨Lg, hLg⟩ := hgp.smooth
  obtain ⟨Lh, hLh⟩ := hfm.smooth
  obtain ⟨Li, hLi⟩ := hgm.smooth
  let L := max (max Lf Lg) (max Lh Li)
  have hLf' : ContDiffOn ℝ ∞ fp (Ioi L) :=
    hLf.mono (Ioi_subset_Ioi ((le_max_left Lf Lg).trans (le_max_left _ _)))
  have hLg' : ContDiffOn ℝ ∞ gp (Ioi L) :=
    hLg.mono (Ioi_subset_Ioi ((le_max_right Lf Lg).trans (le_max_left _ _)))
  have hLh' : ContDiffOn ℝ ∞ fm (Ioi L) :=
    hLh.mono (Ioi_subset_Ioi ((le_max_left Lh Li).trans (le_max_right _ _)))
  have hLi' : ContDiffOn ℝ ∞ gm (Ioi L) :=
    hLi.mono (Ioi_subset_Ioi ((le_max_right Lh Li).trans (le_max_right _ _)))
  obtain ⟨J, hJ, hInv⟩ := homogeneousNormalizedInverse_bound _ _ hp hm
  obtain ⟨A, hA, ha⟩ := (homogeneousNormalizedEulerColumn_bound νp νm fp gp hfp hgp n).bound 0
  obtain ⟨B, hB, hb⟩ := (homogeneousNormalizedEulerColumn_bound νp νm fm gm hfm hgm n).bound 0
  refine ⟨(A + B) * J, mul_nonneg (add_nonneg hA hB) hJ, ?_⟩
  filter_upwards [hInv, ha, hb, eventually_gt_atTop L] with t hi htA htB htL
  simp only [iteratedDeriv_zero, zero_mul, Real.exp_zero, mul_one] at htA htB
  have hnormp : ‖Complex.exp (νp * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnormm : ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simpa only [hν] using (show ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νm.re * t) by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  refine ⟨?_, ?_⟩
  · simp only [homogeneousPhysicalLogColumn_diagonal, homogeneousDiagonal_det]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hi.1
  · rw [homogeneousPhysicalLogColumn_euler νp νm fp gp L hLf' hLg' n t htL,
      homogeneousPhysicalLogColumn_euler νp νm fm gm L hLh' hLi' n t htL]
    simp only [homogeneousPhysicalLogColumn_diagonal]
    apply (homogeneousDiagonal_remainder_norm _ _ (Real.exp (νp.re * t))
      (Real.exp_pos _) hnormp hnormm (fp t, gp t) (fm t, gm t) _ _ hi.1).trans
    apply (mul_le_mul_of_nonneg_right (homogeneousTwoColumns_norm _ _) (norm_nonneg _)).trans
    exact mul_le_mul (add_le_add htA htB) hi.2 (norm_nonneg _)
      (add_nonneg hA hB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingRobin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing Robin error in logarithmic radius

The normalized first derivatives decay like `exp (-2t)`. The equal-modulus
physical diagonal transfers that decay to the full two-channel Robin map.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

private theorem norm_pair_le_sum (u v : ℂ) : ‖(u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg v]) (by linarith [norm_nonneg u])

theorem homogeneousOutgoingRobin_error (νp νm : ℂ) (hν : νp.re = νm.re)
    (fp gp fm gm : ℝ → ℂ)
    (hp : Tendsto (fun t => (fp t, gp t)) atTop (𝓝 (1, 0)))
    (hm : Tendsto (fun t => (fm t, gm t)) atTop (𝓝 (0, 1)))
    (hfp : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv fp t‖ ≤ A * Real.exp (-2 * t))
    (hgp : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv gp t‖ ≤ A * Real.exp (-2 * t))
    (hfm : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv fm t‖ ≤ A * Real.exp (-2 * t))
    (hgm : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in atTop, ‖deriv gm t‖ ≤ A * Real.exp (-2 * t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in atTop,
      ‖spectralRobinOperator (homogeneousPhysicalLogColumn νp νm fp gp t)
          (homogeneousPhysicalLogColumn νp νm fm gm t)
          (homogeneousPhysicalLogDerivativeColumn νp νm fp gp t)
          (homogeneousPhysicalLogDerivativeColumn νp νm fm gm t) -
        homogeneousDiagonal νp νm‖ ≤ M * Real.exp (-2 * t) := by
  obtain ⟨J, hJ, hInv⟩ := homogeneousNormalizedInverse_bound _ _ hp hm
  obtain ⟨A, hA, ha⟩ := hfp
  obtain ⟨B, hB, hb⟩ := hgp
  obtain ⟨C, hC, hc⟩ := hfm
  obtain ⟨D, hD, hd⟩ := hgm
  refine ⟨(A + B + C + D) * J, by positivity, ?_⟩
  filter_upwards [hInv, ha, hb, hc, hd] with t hi htA htB htC htD
  have hnormp : ‖Complex.exp (νp * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnormm : ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νp.re * t) := by
    simpa only [hν] using (show ‖Complex.exp (νm * (t : ℂ))‖ = Real.exp (νm.re * t) by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero])
  have hpair : ‖(deriv fp t, deriv gp t)‖ + ‖(deriv fm t, deriv gm t)‖ ≤
      (A + B + C + D) * Real.exp (-2 * t) := by
    calc
      _ ≤ (‖deriv fp t‖ + ‖deriv gp t‖) + (‖deriv fm t‖ + ‖deriv gm t‖) :=
        add_le_add (norm_pair_le_sum _ _) (norm_pair_le_sum _ _)
      _ ≤ (A * Real.exp (-2 * t) + B * Real.exp (-2 * t)) +
          (C * Real.exp (-2 * t) + D * Real.exp (-2 * t)) :=
        add_le_add (add_le_add htA htB) (add_le_add htC htD)
      _ = _ := by ring
  have hh := homogeneousDiagonal_robin_bound _ _ (Real.exp (νp.re * t)) (Real.exp_pos _)
    hnormp hnormm (fp t, gp t) (fm t, gm t) (deriv fp t, deriv gp t) (deriv fm t, deriv gm t)
    hi.1 (homogeneousDiagonal νp νm) (homogeneousDiagonal_commute _ _ _ _)
  simp only [homogeneousPhysicalLogColumn_diagonal, homogeneousPhysicalLogDerivativeColumn]
  apply hh.trans
  have h := mul_le_mul hpair hi.2 (norm_nonneg _)
    (show 0 ≤ (A + B + C + D) * Real.exp (-2 * t) by positivity)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem homogeneousLogRobin_error_to_radial
    (A : ℝ → V →L[ℂ] V) (K : V →L[ℂ] V) (M : ℝ)
    (hA : ∀ᶠ t in atTop, ‖A t - K‖ ≤ M * Real.exp (-2 * t)) :
    ∀ᶠ r : ℝ in atTop,
      ‖r⁻¹ • A (Real.log r) - r⁻¹ • K‖ ≤ M / r ^ (3 : ℕ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually hA,
    eventually_gt_atTop (0 : ℝ)] with r hAr hr
  rw [← smul_sub (r⁻¹ : ℝ) (A (Real.log r)) K,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  apply (mul_le_mul_of_nonneg_left hAr (inv_nonneg.mpr hr.le)).trans_eq
  have he : Real.exp (-2 * Real.log r) = (r * r)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hr]
  rw [he]
  field_simp [hr.ne']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCanonicalLogEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Robin and derivative-row estimates for the canonical outgoing columns

Both estimates follow from the already constructed all-order expansions.
The physical powers cancel between the value matrix and its inverse.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneous_canonical_outgoing_log_estimates
    (ν νp νm eta b : ℂ) (m : ℕ) (L : ℝ)
    (hX : HasRadialExterior ν m b L) (hν : νp.re = νm.re)
    (Yp Ym : ℝ → V₄)
    (hYp : ∀ t, 0 ≤ t → HasDerivAt Yp (circularLeadingField t (Yp t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Yp t)) t)
    (hYm : ∀ t, 0 ≤ t → HasDerivAt Ym (circularLeadingField t (Ym t) +
      circularBoundedField νp νm eta m (radialExteriorCanonical ν m b L t).1 (Ym t)) t)
    (hplim : Tendsto Yp atTop (𝓝 (((1 : ℂ), 0), (0, 0))))
    (hmlim : Tendsto Ym atTop (𝓝 (((0 : ℂ), 0), (1, 0))))
    (hpall : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Yp t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) (1, 0) j) t +
          circularUnweight (2 * (j : ℝ)) v t)
    (hmall : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
      Ym t = circularPolynomialJet
        (spectralOutgoingPolynomial νp νm eta m (radialExteriorExpansion ν m b j) (0, 1) j) t +
          circularUnweight (2 * (j : ℝ)) v t) :
    let Fp := homogeneousPhysicalLogColumn νp νm (fun t => (Yp t).1.1) (fun t => (Yp t).2.1)
    let Fm := homogeneousPhysicalLogColumn νp νm (fun t => (Ym t).1.1) (fun t => (Ym t).2.1)
    let Dp := homogeneousPhysicalLogDerivativeColumn νp νm
      (fun t => (Yp t).1.1) (fun t => (Yp t).2.1)
    let Dm := homogeneousPhysicalLogDerivativeColumn νp νm
      (fun t => (Ym t).1.1) (fun t => (Ym t).2.1)
    (∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (Fp t) (Fm t) ≠ 0 ∧
      ‖spectralTwoColumns (homogeneousEulerDeriv Fp N t) (homogeneousEulerDeriv Fm N t) *
        spectralValueInverse (Fp t) (Fm t)‖ ≤ K) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in atTop,
      ‖spectralRobinOperator (Fp t) (Fm t) (Dp t) (Dm t) -
        homogeneousDiagonal νp νm‖ ≤ M * Real.exp (-2 * t)) := by
  intro Fp Fm Dp Dm
  obtain ⟨hfp, hgp⟩ := homogeneous_canonical_circular_value_logJets
    ν νp νm eta b m L hX Yp (1, 0) hYp hplim hpall
  obtain ⟨hfm, hgm⟩ := homogeneous_canonical_circular_value_logJets
    ν νp νm eta b m L hX Ym (0, 1) hYm hmlim hmall
  have hp : Tendsto (fun t => ((Yp t).1.1, (Yp t).2.1)) atTop (𝓝 (1, 0)) :=
    hplim.fst_nhds.fst_nhds.prodMk_nhds hplim.snd_nhds.fst_nhds
  have hm : Tendsto (fun t => ((Ym t).1.1, (Ym t).2.1)) atTop (𝓝 (0, 1)) :=
    hmlim.fst_nhds.fst_nhds.prodMk_nhds hmlim.snd_nhds.fst_nhds
  constructor
  · intro N
    exact homogeneousOutgoingDerivativeRows_bound νp νm hν
      _ _ _ _ hfp hgp hfm hgm hp hm N
  · obtain ⟨hdp, hdp'⟩ := homogeneous_canonical_circular_positive_derivatives
      ν νp νm eta b m L hX Yp (1, 0) hYp hplim hpall
    obtain ⟨hdm, hdm'⟩ := homogeneous_canonical_circular_positive_derivatives
      ν νp νm eta b m L hX Ym (0, 1) hYm hmlim hmall
    apply homogeneousOutgoingRobin_error νp νm hν _ _ _ _ hp hm
    · simpa only [iteratedDeriv_one] using hdp 1 zero_lt_one
    · simpa only [iteratedDeriv_one] using hdp' 1 zero_lt_one
    · simpa only [iteratedDeriv_one] using hdm 1 zero_lt_one
    · simpa only [iteratedDeriv_one] using hdm' 1 zero_lt_one

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact logarithmic form of the original physical radial equation -/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousLogRadialDamping_eq (t : ℝ) :
    homogeneousLogRadialDamping t =
      Real.exp t • homogeneousRadialDamping (Real.exp t) - 1 := by
  have hr : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have he : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  all_goals
    simp only [homogeneousLogRadialDamping, homogeneousLogFastDiagonal,
      homogeneousRadialDamping, spectralTwoColumns_apply, add_apply, sub_apply,
      smul_apply, one_apply_eq_self, ContinuousLinearMap.ofNat_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, nsmul_eq_mul, mul_zero,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_natCast, Prod.snd_natCast,
      add_zero, zero_add, he, Complex.ofReal_mul]
    field_simp [hr]
    ring

theorem homogeneousLogRadialStiffness_eq (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (t : ℝ) :
    homogeneousLogRadialStiffness νp νm eta m Q t =
      (Real.exp t) ^ 2 • homogeneousRadialStiffness νp νm eta m (Q t) (Real.exp t) := by
  have hr : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have he : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [two_mul, Real.exp_add]
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  all_goals
    simp only [homogeneousLogRadialStiffness, homogeneousRadialStiffness,
      spectralTwoColumns_apply, add_apply, smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, mul_zero,
      add_zero, zero_add, he, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [hr]
    ring

theorem homogeneousLogEquation_transform (U W : ℝ → V) (B C : End) (t : ℝ)
    (hU : HasDerivAt U (W (Real.exp t)) (Real.exp t))
    (hW : HasDerivAt W (-B (W (Real.exp t)) - C (U (Real.exp t))) (Real.exp t)) :
    HasDerivAt (fun s => U (Real.exp s)) (Real.exp t • W (Real.exp t)) t ∧
    HasDerivAt (fun s => Real.exp s • W (Real.exp s))
      (-((Real.exp t • B - 1) (Real.exp t • W (Real.exp t))) -
        ((Real.exp t) ^ 2 • C) (U (Real.exp t))) t := by
  refine ⟨hU.scomp t (Real.hasDerivAt_exp t), ?_⟩
  apply ((Real.hasDerivAt_exp t).smul (hW.scomp t (Real.hasDerivAt_exp t))).congr_deriv
  simp only [smul_apply, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_neg, smul_smul, pow_two]
  abel

theorem homogeneousPhysicalRadial_logEquation (νp νm eta : ℂ) (m : ℕ)
    (Q : ℝ → ℂ) (U W : ℝ → V) (t : ℝ)
    (hU : HasDerivAt U (W (Real.exp t)) (Real.exp t))
    (hW : HasDerivAt W
      (-homogeneousRadialDamping (Real.exp t) (W (Real.exp t)) -
        homogeneousRadialStiffness νp νm eta m (Q (Real.exp t)) (Real.exp t)
          (U (Real.exp t))) (Real.exp t)) :
    HasDerivAt (fun s => U (Real.exp s)) (Real.exp t • W (Real.exp t)) t ∧
    HasDerivAt (fun s => Real.exp s • W (Real.exp s))
      (-homogeneousLogRadialDamping t (Real.exp t • W (Real.exp t)) -
        homogeneousLogRadialStiffness νp νm eta m (fun s => Q (Real.exp s)) t
          (U (Real.exp t))) t := by
  rw [homogeneousLogRadialDamping_eq, homogeneousLogRadialStiffness_eq]
  exact homogeneousLogEquation_transform U W _ _ t hU hW

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A power lower bound for a nonzero transverse radial defect

The large imaginary diagonal in the radial equation does not enter this
energy estimate. An integrable `O(r⁻³)` perturbation only changes the
positive lower-bound constant, not the radial power.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPairEnergy_nonneg (w : V) : 0 ≤ homogeneousPairEnergy w := by
  unfold homogeneousPairEnergy
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem homogeneousPairEnergy_eq_norms (w : V) :
    homogeneousPairEnergy w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  simp only [homogeneousPairEnergy, Complex.normSq_eq_norm_sq]

theorem homogeneousPairEnergy_lower (w : V) : ‖w‖ ^ 2 ≤ homogeneousPairEnergy w := by
  rw [Prod.norm_def, homogeneousPairEnergy_eq_norms]
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖w.1‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖w.2‖]

theorem homogeneousPairEnergy_upper (w : V) : homogeneousPairEnergy w ≤ 2 * ‖w‖ ^ 2 := by
  rw [homogeneousPairEnergy_eq_norms]
  have h₁ := (sq_le_sq₀ (norm_nonneg w.1) (norm_nonneg w)).2 (norm_fst_le w)
  have h₂ := (sq_le_sq₀ (norm_nonneg w.2) (norm_nonneg w)).2 (norm_snd_le w)
  linarith

theorem homogeneousPairEnergy_pos {w : V} (hw : w ≠ 0) :
    0 < homogeneousPairEnergy w :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hw)) (homogeneousPairEnergy_lower w)

theorem homogeneousPairReal_bound (u v : V) :
    |homogeneousPairReal u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  calc
    |homogeneousPairReal u v| ≤ ‖star u.1 * v.1 + star u.2 * v.2‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖star u.1 * v.1‖ + ‖star u.2 * v.2‖ := norm_add_le _ _
    _ = ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ := by simp only [norm_mul, norm_star]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
      (mul_le_mul (norm_fst_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by ring

theorem homogeneousComplexNormSq_hasDerivAt {u : ℝ → ℂ} {v : ℂ} {r : ℝ}
    (hu : HasDerivAt u v r) :
    HasDerivAt (fun t => Complex.normSq (u t)) (2 * (star (u r) * v).re) r := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hu.star.mul hu)
  convert! h using 1
  · ext t
    simp [Complex.normSq_apply, Complex.mul_re]
  · simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

theorem homogeneousPairEnergy_hasDerivAt {w : ℝ → V} {v : V} {r : ℝ}
    (hw : HasDerivAt w v r) :
    HasDerivAt (fun t => homogeneousPairEnergy (w t))
      (2 * homogeneousPairReal (w r) v) r := by
  convert! (homogeneousComplexNormSq_hasDerivAt (homogeneousPair_fst_hasDerivAt hw)).add
    (homogeneousComplexNormSq_hasDerivAt (homogeneousPair_snd_hasDerivAt hw)) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [homogeneousPairReal, Complex.add_re]
  ring

theorem homogeneousPairReal_damping (w e : V) (d omega₁ omega₂ : ℝ) :
    homogeneousPairReal w
      (-((d : ℂ) + Complex.I * omega₁) * w.1 - e.1,
        -((d : ℂ) + Complex.I * omega₂) * w.2 - e.2) =
      -d * homogeneousPairEnergy w - homogeneousPairReal w e := by
  simp only [homogeneousPairReal, homogeneousPairEnergy, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem homogeneousPairEnergy_damping_lower (w e : V) (d omega₁ omega₂ M r : ℝ)
    (hM : 0 ≤ M) (hr : 0 < r) (he : ‖e‖ ≤ M / r ^ 3 * ‖w‖) :
    -(2 * d / r + 4 * M / r ^ 3) * homogeneousPairEnergy w ≤
      2 * homogeneousPairReal w
        (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁) * w.1 - e.1,
          -(((d / r : ℝ) : ℂ) + Complex.I * omega₂) * w.2 - e.2) := by
  rw [homogeneousPairReal_damping]
  have hR : homogeneousPairReal w e ≤ 2 * (M / r ^ 3) * homogeneousPairEnergy w := by
    calc
      homogeneousPairReal w e ≤ |homogeneousPairReal w e| := le_abs_self _
      _ ≤ 2 * ‖w‖ * ‖e‖ := homogeneousPairReal_bound w e
      _ ≤ 2 * ‖w‖ * (M / r ^ 3 * ‖w‖) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2 * (M / r ^ 3) * ‖w‖ ^ 2 := by ring
      _ ≤ 2 * (M / r ^ 3) * homogeneousPairEnergy w :=
        mul_le_mul_of_nonneg_left (homogeneousPairEnergy_lower w) (by positivity)
  have heq : -(2 * d / r + 4 * M / r ^ 3) * homogeneousPairEnergy w =
      2 * (-(d / r) * homogeneousPairEnergy w -
        2 * (M / r ^ 3) * homogeneousPairEnergy w) := by ring
  rw [heq]
  linarith

theorem homogeneousDefectWeight_hasDerivAt (d M r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousDefectWeight d M)
      ((2 * d / r + 4 * M / r ^ 3) * homogeneousDefectWeight d M r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_mul (2 * d)
  have hinv := ((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr.ne')
  have h := (hlog.sub (hinv.const_mul (2 * M))).exp
  apply h.congr_deriv
  change homogeneousDefectWeight d M r *
      (2 * d * r⁻¹ - 2 * M * (-(2 * r ^ (2 - 1) * 1) / (r ^ 2) ^ 2)) =
    (2 * d / r + 4 * M / r ^ 3) * homogeneousDefectWeight d M r
  rw [mul_comm (homogeneousDefectWeight d M r)]
  congr 1
  norm_num
  field_simp [hr.ne']
  ring

theorem homogeneousDefectWeight_pos (d M r : ℝ) : 0 < homogeneousDefectWeight d M r :=
  Real.exp_pos _

theorem homogeneousDefectWeight_le (d M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    homogeneousDefectWeight d M r ≤ r ^ (2 * d) := by
  rw [Real.rpow_def_of_pos hr]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ 2 * M / r ^ 2 := by positivity
  nlinarith

/-- The normalized squared defect is monotone on every positive tail. -/
theorem homogeneousDefectEnergy_monotone (E E' : ℝ → ℝ) (d M R : ℝ)
    (hR : 0 < R) (hE : ∀ r, R ≤ r → HasDerivAt E (E' r) r)
    (hlower : ∀ r, R ≤ r → -(2 * d / r + 4 * M / r ^ 3) * E r ≤ E' r) :
    MonotoneOn (fun r => homogeneousDefectWeight d M r * E r) (Ici R) := by
  have hd : ∀ r, R ≤ r → HasDerivAt
      (fun t => homogeneousDefectWeight d M t * E t)
      (homogeneousDefectWeight d M r *
        ((2 * d / r + 4 * M / r ^ 3) * E r + E' r)) r := by
    intro r hr
    convert! (homogeneousDefectWeight_hasDerivAt d M r (hR.trans_le hr)).mul (hE r hr) using 1
    all_goals try with_reducible_and_instances rfl
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici R)
  · intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [(hd r (interior_subset hr)).deriv]
    apply mul_nonneg (homogeneousDefectWeight_pos d M r).le
    linarith [hlower r (interior_subset hr)]

/-- A positive squared defect stays above a positive multiple of its radial power. -/
theorem homogeneousDefectEnergy_power_lower (E E' : ℝ → ℝ) (d M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hE0 : 0 < E R)
    (hEn : ∀ r, R ≤ r → 0 ≤ E r)
    (hE : ∀ r, R ≤ r → HasDerivAt E (E' r) r)
    (hlower : ∀ r, R ≤ r → -(2 * d / r + 4 * M / r ^ 3) * E r ≤ E' r) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, R ≤ r → c ≤ r ^ (2 * d) * E r := by
  refine ⟨homogeneousDefectWeight d M R * E R,
    mul_pos (homogeneousDefectWeight_pos d M R) hE0, ?_⟩
  intro r hr
  exact ((homogeneousDefectEnergy_monotone E E' d M R hR hE hlower)
    (show R ∈ Ici R by simp only [mem_Ici, le_refl]) hr hr).trans
      (mul_le_mul_of_nonneg_right
        (homogeneousDefectWeight_le d M r hM (hR.trans_le hr)) (hEn r hr))

theorem homogeneousDefect_nonzero_power_bound
    (W e : ℝ → V) (omega₁ omega₂ : ℝ → ℝ) (d M R : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hW0 : W R ≠ 0)
    (hW : ∀ r, R ≤ r → HasDerivAt W
      (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁ r) * (W r).1 - (e r).1,
        -(((d / r : ℝ) : ℂ) + Complex.I * omega₂ r) * (W r).2 - (e r).2) r)
    (he : ∀ r, R ≤ r → ‖e r‖ ≤ M / r ^ 3 * ‖W r‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, R ≤ r →
      c ≤ r ^ (2 * d) * homogeneousPairEnergy (W r) := by
  apply homogeneousDefectEnergy_power_lower
    (fun r => homogeneousPairEnergy (W r))
    (fun r => 2 * homogeneousPairReal (W r)
      (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁ r) * (W r).1 - (e r).1,
        -(((d / r : ℝ) : ℂ) + Complex.I * omega₂ r) * (W r).2 - (e r).2))
    d M R hM hR (homogeneousPairEnergy_pos hW0)
    (fun r _ => homogeneousPairEnergy_nonneg (W r))
  · intro r hr
    exact homogeneousPairEnergy_hasDerivAt (hW r hr)
  · intro r hr
    exact homogeneousPairEnergy_damping_lower (W r) (e r) d (omega₁ r) (omega₂ r)
      M r hM (hR.trans_le hr) (he r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFastTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fast radial exponent cannot satisfy the top-derivative condition

Only the elementary power comparison is used here.  Applying it to an
actual slow/fast decomposition still requires the normalized asymptotic
formula for that solution; no decomposition is postulated as an input.
-/

open MeasureTheory Set Filter Topology

namespace DefocusingNLS

/-- The exponent in the manuscript's fast kth derivative is above the
radial L² threshold throughout the counting half-plane. -/
theorem fast_derivative_exponent (a reLam : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hLam : -(1 / 32 : ℝ) ≤ reLam) (hk : 7 ≤ k) :
    -6 < (k : ℝ) - 12 + 2 * (a + reLam) := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialPairL2
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two-channel radial L² obstruction

A lower bound for the sum of the two squared amplitudes already excludes
joint square integrability. No fixed choice of a dominant channel is needed.
-/

open Set MeasureTheory Filter Topology

namespace DefocusingNLS

theorem radial_pair_energy_integrable (f g : ℝ → ℂ) (R : ℝ)
    (hf : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R))
    (hg : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) :
    IntegrableOn (fun r => r ^ (11 : ℕ) * homogeneousPairEnergy (f r, g r)) (Ioi R) := by
  convert! hf.add hg using 1
  all_goals try with_reducible_and_instances rfl
  ext r
  simp only [homogeneousPairEnergy_eq_norms, Pi.add_apply]
  ring

theorem radial_pair_not_integrable_of_energy_lower
    (f g : ℝ → ℂ) (R beta c : ℝ) (hc : 0 < c) (hb : -6 ≤ beta)
    (hlower : ∀ᶠ r in atTop, c * r ^ (2 * beta) ≤ homogeneousPairEnergy (f r, g r)) :
    ¬ (IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R) ∧
      IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) := by
  rintro ⟨hf, hg⟩
  have hE := radial_pair_energy_integrable f g R hf hg
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlower
  let A := max (max R T) 1
  have hAR : R ≤ A := (le_max_left R T).trans (le_max_left _ _)
  have hAT : T ≤ A := (le_max_right R T).trans (le_max_left _ _)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall : IntegrableOn (fun r : ℝ => c * r ^ (11 + 2 * beta)) (Ioi A) := by
    apply (hE.mono_set (Ioi_subset_Ioi hAR)).mono'
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hA.trans hr
    have hp : c * r ^ (11 + 2 * beta) = r ^ (11 : ℕ) * (c * r ^ (2 * beta)) := by
      rw [Real.rpow_add hr0]
      simp only [Real.rpow_ofNat]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hp]
    exact mul_le_mul_of_nonneg_left (hT r (hAT.trans hr.le)) (by positivity)
  have hpower : IntegrableOn (fun r : ℝ => r ^ (11 + 2 * beta)) (Ioi A) := by
    have h := hsmall.const_mul c⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  have hrp : ¬ IntegrableOn (fun r : ℝ => r ^ (11 + 2 * beta)) (Ioi A) := by
    intro h
    have : 11 + 2 * beta < -1 :=
      integrableAtFilter_rpow_atTop_iff.mp ⟨Ioi A, Ioi_mem_atTop A, h⟩
    linarith
  exact hrp hpower

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The lower-order remainder cannot hide a transverse defect

This is the scalar final step after differentiating the original ODE:
the slowly varying value term is negligible compared with the forced
high-derivative power of a nonzero transverse component.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem radial_pair_not_integrable_of_defect_remainder
    (f g : ℝ → ℂ) (E : ℝ → ℝ) (R beta d c C B : ℝ) (N : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hb : -6 ≤ beta - d)
    (hgap : 0 < (N : ℝ) + beta - d)
    (hElower : ∀ᶠ r in atTop, c ≤ r ^ (2 * d) * E r)
    (hderiv : ∀ᶠ r in atTop, r ^ (2 * beta) * E r ≤
      C * homogeneousPairEnergy (f r, g r) + B * r ^ (-2 * (N : ℝ))) :
    ¬ (IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R) ∧
      IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) := by
  let delta := 2 * ((N : ℝ) + beta - d)
  have hdelta : 0 < delta := by dsimp only [delta] <;> linarith
  have hsmall : ∀ᶠ r : ℝ in atTop, B * r ^ (-delta) ≤ c / 2 := by
    have hh : Tendsto (fun r : ℝ => B * r ^ (-delta)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (y := delta) hdelta).const_mul B
    have hh' := hh.eventually (gt_mem_nhds (half_pos hc))
    exact hh'.mono (fun _ h => h.le)
  apply radial_pair_not_integrable_of_energy_lower f g R (beta - d) (c / (2 * C))
    (by positivity) hb
  filter_upwards [hElower, hderiv, hsmall, eventually_gt_atTop (0 : ℝ)] with r hE hD hB hr
  have hp₁ : r ^ (2 * (beta - d)) * r ^ (2 * d) = r ^ (2 * beta) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hp₂ : r ^ (-delta) * r ^ (2 * (beta - d)) = r ^ (-2 * (N : ℝ)) := by
    rw [← Real.rpow_add hr]
    congr 1
    dsimp only [delta]
    ring
  have hE' := mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hr.le (2 * (beta - d)))
  rw [← mul_assoc, hp₁] at hE'
  have hB' := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hr.le (2 * (beta - d)))
  rw [mul_assoc B, hp₂] at hB'
  have hmain : c / 2 * r ^ (2 * (beta - d)) ≤ C * homogeneousPairEnergy (f r, g r) := by
    nlinarith [hE'.trans hD]
  apply (mul_le_mul_iff_right₀ hC).mp
  calc
    C * (c / (2 * C) * r ^ (2 * (beta - d))) = c / 2 * r ^ (2 * (beta - d)) := by
      field_simp
    _ ≤ C * homogeneousPairEnergy (f r, g r) := hmain

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDefectComparison
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact derivative-row comparison implies the radial L² obstruction

This is the quantitative two-channel inequality used after the falling-Euler
row and the differentiated outgoing remainder have been identified.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPair_energy_control (w x : V) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : c * a * ‖w‖ ≤ ‖x‖ + b) :
    a ^ 2 * homogeneousPairEnergy w ≤
      (4 / c ^ 2) * homogeneousPairEnergy x + (4 / c ^ 2) * b ^ 2 := by
  have hs : (c * a * ‖w‖) ^ 2 ≤ (‖x‖ + b) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 h
  have hew := mul_le_mul_of_nonneg_left (homogeneousPairEnergy_upper w)
    (sq_nonneg (c * a))
  have hex := homogeneousPairEnergy_lower x
  have hsum : (‖x‖ + b) ^ 2 ≤ 2 * homogeneousPairEnergy x + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - b)]
  have htotal : c ^ 2 * (a ^ 2 * homogeneousPairEnergy w) ≤
      4 * homogeneousPairEnergy x + 4 * b ^ 2 := by
    calc
      _ ≤ 2 * (c * a * ‖w‖) ^ 2 := by convert hew using 1 <;> first | (with_reducible_and_instances rfl) | ring
      _ ≤ 2 * (‖x‖ + b) ^ 2 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ _ := by linarith
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hc)).2
    (show a ^ 2 * homogeneousPairEnergy w * c ^ 2 ≤
      4 * homogeneousPairEnergy x + 4 * b ^ 2 by simpa only [mul_comm] using htotal)
  convert hdiv using 1
  all_goals try with_reducible_and_instances rfl
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEulerPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Falling Euler derivatives are the actual radial derivatives

This identity converts the exact logarithmic coefficient recurrence back to
the top physical derivative occurring in the homogeneous Sobolev norm.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousPair_iteratedDeriv_smooth (U : ℝ → V)
    (hU : ContDiffOn ℝ ∞ U (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n U) (Ioi 0) := by
  induction n with
  | zero => simpa using hU
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem homogeneousEulerDeriv_physical (U : ℝ → V)
    (hU : ContDiffOn ℝ ∞ U (Ioi 0)) (n : ℕ) (t : ℝ) :
    homogeneousEulerDeriv (fun s => U (Real.exp s)) n t =
      Real.exp ((n : ℝ) * t) • iteratedDeriv n U (Real.exp t) := by
  induction n generalizing t with
  | zero => simp [homogeneousEulerDeriv]
  | succ n ih =>
      have heq : homogeneousEulerDeriv (fun s => U (Real.exp s)) n =
          (fun s => Real.exp ((n : ℝ) * s) • iteratedDeriv n U (Real.exp s)) := funext ih
      have hUn : HasDerivAt (iteratedDeriv n U) (iteratedDeriv (n + 1) U (Real.exp t))
          (Real.exp t) := by
        rw [iteratedDeriv_succ]
        exact (((homogeneousPair_iteratedDeriv_smooth U hU n) _ (Real.exp_pos t)).contDiffAt
          (Ioi_mem_nhds (Real.exp_pos t))).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.hasDerivAt
      have hUt : HasDerivAt (fun s => iteratedDeriv n U (Real.exp s))
          (Real.exp t • iteratedDeriv (n + 1) U (Real.exp t)) t :=
        hUn.scomp t (Real.hasDerivAt_exp t)
      have hweight : HasDerivAt (fun s : ℝ => Real.exp ((n : ℝ) * s))
          ((n : ℝ) * Real.exp ((n : ℝ) * t)) t := by
        convert ((hasDerivAt_id t).const_mul (n : ℝ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
      have hh := hweight.smul hUt
      change HasDerivAt (fun s => Real.exp ((n : ℝ) * s) • iteratedDeriv n U (Real.exp s)) _ t at hh
      change deriv (homogeneousEulerDeriv (fun s => U (Real.exp s)) n) t -
        (n : ℝ) • homogeneousEulerDeriv (fun s => U (Real.exp s)) n t = _
      rw [heq, hh.deriv]
      simp only [smul_smul]
      have hexp : Real.exp ((n : ℝ) * t) * Real.exp t = Real.exp (((n + 1 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingComparison
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The high radial derivative detects the transverse outgoing defect

The exact Euler recurrence separates its velocity row from the outgoing
remainder. Dividing by the physical derivative scaling gives the power
comparison used with radial square integrability.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

theorem homogeneousEulerRows_defect_identity
    (B C : ℝ → End) (u v du dv F G : ℝ → V) (L : ℝ)
    (hB : ContDiffOn ℝ ∞ B (Ioi L)) (hC : ContDiffOn ℝ ∞ C (Ioi L))
    (hu : ∀ t, L < t → HasDerivAt u (du t) t)
    (hv : ∀ t, L < t → HasDerivAt v (dv t) t)
    (hdu : ∀ t, L < t → HasDerivAt du (-B t (du t) - C t (u t)) t)
    (hdv : ∀ t, L < t → HasDerivAt dv (-B t (dv t) - C t (v t)) t)
    (hF : ∀ t, L < t → HasDerivAt F (G t) t)
    (hG : ∀ t, L < t → HasDerivAt G (-B t (G t) - C t (F t)) t)
    (n : ℕ) (t : ℝ) (ht : L < t) (hd : spectralValueDet (u t) (v t) ≠ 0) :
    homogeneousEulerDeriv F n t =
      (homogeneousEulerRows B C n).2 t
        (G t - spectralRobinOperator (u t) (v t) (du t) (dv t) (F t)) +
      (spectralTwoColumns (homogeneousEulerDeriv u n t)
        (homogeneousEulerDeriv v n t) * spectralValueInverse (u t) (v t)) (F t) := by
  rw [homogeneousEulerRows_identity B C F G L hB hC hF hG n t ht,
    ← homogeneousEulerRows_outgoing_remainder B C u v du dv L hB hC
      hu hv hdu hdv n t ht hd]
  simp only [add_apply, mul_apply_eq_comp, map_sub]
  abel

theorem homogeneousLogRow_norm_comparison
    (U W H : V) (T R : End) (r c K M : ℝ) (n : ℕ)
    (hr : 0 < r) (hK : 0 ≤ K)
    (hrow : c * r ^ (2 * n) * ‖r • W‖ ≤ ‖T (r • W)‖)
    (hidentity : r ^ (n + 1) • H = T (r • W) + R U)
    (hR : ‖R‖ ≤ K) (hU : ‖U‖ ≤ M) :
    c * r ^ n * ‖W‖ ≤ ‖H‖ + K * M / r ^ (n + 1) := by
  have hRnorm : ‖R U‖ ≤ K * M :=
    (ContinuousLinearMap.le_opNorm R U).trans
      (mul_le_mul hR hU (norm_nonneg _) hK)
  have htri : ‖T (r • W)‖ ≤ r ^ (n + 1) * ‖H‖ + K * M := by
    calc
      _ = ‖r ^ (n + 1) • H - R U‖ := by rw [hidentity, add_sub_cancel_right]
      _ ≤ ‖r ^ (n + 1) • H‖ + ‖R U‖ := norm_sub_le _ _
      _ ≤ r ^ (n + 1) * ‖H‖ + K * M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)]
        exact add_le_add le_rfl hRnorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hrow
  have hp : r ^ (2 * n) * r = r ^ n * r ^ (n + 1) := by
    rw [two_mul, pow_add, pow_succ]
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos hr (n + 1))).mp
  calc
    (c * r ^ n * ‖W‖) * r ^ (n + 1) = c * (r ^ n * r ^ (n + 1)) * ‖W‖ := by ring
    _ = c * r ^ (2 * n) * (r * ‖W‖) := by rw [← hp]; ring
    _ ≤ r ^ (n + 1) * ‖H‖ + K * M := hrow.trans htri
    _ = (‖H‖ + K * M / r ^ (n + 1)) * r ^ (n + 1) := by
      field_simp [hr.ne']

theorem homogeneousLogRow_energy_comparison
    (U W H : V) (T R : End) (r c K M : ℝ) (n : ℕ)
    (hr : 0 < r) (hc : 0 < c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hrow : c * r ^ (2 * n) * ‖r • W‖ ≤ ‖T (r • W)‖)
    (hidentity : r ^ (n + 1) • H = T (r • W) + R U)
    (hR : ‖R‖ ≤ K) (hU : ‖U‖ ≤ M) :
    r ^ (2 * (n : ℝ)) * homogeneousPairEnergy W ≤
      (4 / c ^ 2) * homogeneousPairEnergy H +
        (4 / c ^ 2) * (K * M) ^ 2 * r ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
  have he := homogeneousPair_energy_control W H (r ^ n)
    (K * M / r ^ (n + 1)) c (pow_nonneg hr.le _) (by positivity) hc
    (homogeneousLogRow_norm_comparison U W H T R r c K M n hr hK
      hrow hidentity hR hU)
  have hp : r ^ (2 * (n : ℝ)) = (r ^ n) ^ 2 := by
    rw [mul_comm (2 : ℝ), Real.rpow_mul hr.le, Real.rpow_ofNat, Real.rpow_natCast]
  have hq : r ^ (-2 * ((n + 1 : ℕ) : ℝ)) = ((r ^ (n + 1))⁻¹) ^ 2 := by
    rw [show -2 * ((n + 1 : ℕ) : ℝ) = (-((n + 1 : ℕ) : ℝ)) * 2 by ring,
      Real.rpow_mul hr.le, Real.rpow_ofNat, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hp, hq]
  convert he using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv, mul_pow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingDefectZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Radial square integrability forces the outgoing defect to vanish

A nonzero defect has a fixed polynomial energy lower bound. The exact
high-derivative comparison and the twelve-dimensional radial measure
contradict that bound, even with the decaying outgoing remainder present.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "V" => ℂ × ℂ

theorem homogeneousOutgoingDefect_eq_zero
    (W e : ℝ → V) (omega₁ omega₂ : ℝ → ℝ) (f g : ℝ → ℂ)
    (R d M beta C B : ℝ) (N : ℕ)
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 < C)
    (hbeta : -6 ≤ beta - d) (hgap : 0 < (N : ℝ) + beta - d)
    (hW : ∀ r, R ≤ r → HasDerivAt W
      (-(((d / r : ℝ) : ℂ) + Complex.I * omega₁ r) * (W r).1 - (e r).1,
        -(((d / r : ℝ) : ℂ) + Complex.I * omega₂ r) * (W r).2 - (e r).2) r)
    (he : ∀ r, R ≤ r → ‖e r‖ ≤ M / r ^ 3 * ‖W r‖)
    (hcomparison : ∀ᶠ r in atTop, r ^ (2 * beta) * homogeneousPairEnergy (W r) ≤
      C * homogeneousPairEnergy (f r, g r) + B * r ^ (-2 * (N : ℝ)))
    (hf : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R))
    (hg : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) :
    ∀ r, R ≤ r → W r = 0 := by
  intro r hr
  by_contra hn
  obtain ⟨c, hc, hlower⟩ := homogeneousDefect_nonzero_power_bound W e
    omega₁ omega₂ d M r hM (hR.trans_le hr) hn
    (fun s hs => hW s (hr.trans hs)) (fun s hs => he s (hr.trans hs))
  have hlower' : ∀ᶠ s in atTop, c ≤ s ^ (2 * d) * homogeneousPairEnergy (W s) :=
    (eventually_ge_atTop r).mono hlower
  exact radial_pair_not_integrable_of_defect_remainder f g
    (fun s => homogeneousPairEnergy (W s)) R beta d c C B N hc hC
      hbeta hgap hlower' hcomparison ⟨hf, hg⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingDefectEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing Robin estimate gives the exact defect energy equation -/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

private theorem radial_coefficient_split (z : ℂ) (r omega : ℝ) :
    11 / (r : ℂ) + Complex.I * omega + (r⁻¹ : ℝ) • z =
      (((11 + z.re) / r : ℝ) : ℂ) + Complex.I * (omega + z.im / r) := by
  apply Complex.ext
  all_goals
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
    ring

theorem homogeneousOutgoingDefect_damping
    (νp νm : ℂ) (hν : νp.re = νm.re) (A : End) (r : ℝ) (w : V) :
    -(homogeneousRadialDamping r + A) w =
      (-((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (r / 2 + νp.im / r)) * w.1 -
          ((A - r⁻¹ • homogeneousDiagonal νp νm) w).1,
        -((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (-r / 2 + νm.im / r)) * w.2 -
          ((A - r⁻¹ • homogeneousDiagonal νp νm) w).2) := by
  have hp := radial_coefficient_split νp r (r / 2)
  have hm := radial_coefficient_split νm r (-r / 2)
  rw [← hν] at hm
  apply Prod.ext
  all_goals
    simp only [homogeneousRadialDamping, homogeneousDiagonal, spectralTwoColumns_apply,
      add_apply, sub_apply, smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul,
      mul_zero, add_zero, zero_add]
  · have hp' : 11 / (r : ℂ) + Complex.I * r / 2 + (r⁻¹ : ℝ) • νp =
        (((11 + νp.re) / r : ℝ) : ℂ) + Complex.I * (r / 2 + νp.im / r) := by
      convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
    rw [← hp']
    simp only [Complex.real_smul]
    ring
  · have hm' : 11 / (r : ℂ) - Complex.I * r / 2 + (r⁻¹ : ℝ) • νm =
        (((11 + νp.re) / r : ℝ) : ℂ) + Complex.I * (-r / 2 + νm.im / r) := by
      convert hm using 1 <;> first | (with_reducible_and_instances rfl) | (push_cast <;> ring)
    rw [← hm']
    simp only [Complex.real_smul]
    ring

theorem homogeneousOutgoingDefect_hasDerivAt
    (νp νm : ℂ) (hν : νp.re = νm.re) (A : ℝ → End) (W : ℝ → V) (r : ℝ)
    (hW : HasDerivAt W (-(homogeneousRadialDamping r + A r) (W r)) r) :
    HasDerivAt W
      (-((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (r / 2 + νp.im / r)) * (W r).1 -
          ((A r - r⁻¹ • homogeneousDiagonal νp νm) (W r)).1,
        -((((11 + νp.re) / r : ℝ) : ℂ) +
          Complex.I * (-r / 2 + νm.im / r)) * (W r).2 -
          ((A r - r⁻¹ • homogeneousDiagonal νp νm) (W r)).2) r :=
  hW.congr_deriv (homogeneousOutgoingDefect_damping νp νm hν (A r) r (W r))

theorem homogeneousOutgoingDefect_eventually_zero
    (νp νm : ℂ) (hν : νp.re = νm.re) (A : ℝ → End) (W : ℝ → V)
    (f g : ℝ → ℂ) (R beta C B : ℝ) (N : ℕ)
    (hR : 0 < R) (hC : 0 < C)
    (hbeta : -6 ≤ beta - (11 + νp.re))
    (hgap : 0 < (N : ℝ) + beta - (11 + νp.re))
    (hW : ∀ r, R ≤ r → HasDerivAt W
      (-(homogeneousRadialDamping r + A r) (W r)) r)
    (hA : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖A r - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3)
    (hcomparison : ∀ᶠ r in atTop, r ^ (2 * beta) * homogeneousPairEnergy (W r) ≤
      C * homogeneousPairEnergy (f r, g r) + B * r ^ (-2 * (N : ℝ)))
    (hf : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖f r‖ ^ 2) (Ioi R))
    (hg : IntegrableOn (fun r => r ^ (11 : ℕ) * ‖g r‖ ^ 2) (Ioi R)) :
    ∀ᶠ r in atTop, W r = 0 := by
  obtain ⟨M, hM, hAM⟩ := hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp hAM
  let S := max R T
  have hRS : R ≤ S := le_max_left _ _
  have hTS : T ≤ S := le_max_right _ _
  have hzero := homogeneousOutgoingDefect_eq_zero W
    (fun r => (A r - r⁻¹ • homogeneousDiagonal νp νm) (W r))
    (fun r => r / 2 + νp.im / r) (fun r => -r / 2 + νm.im / r)
    f g S (11 + νp.re) M beta C B N (hR.trans_le hRS) hM hC hbeta hgap
    (fun r hr => by
      simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_ofNat] using
        homogeneousOutgoingDefect_hasDerivAt νp νm hν A W r (hW r (hRS.trans hr)))
    (fun r hr => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hT r (hTS.trans hr)) (norm_nonneg _)))
    hcomparison (hf.mono_set (Ioi_subset_Ioi hRS)) (hg.mono_set (Ioi_subset_Ioi hRS))
  exact (eventually_ge_atTop S).mono hzero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularRank
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regular normalization at the origin forces independence at every positive matching radius. -/

open Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralRegularField_add (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z W : E₄) :
    spectralRegularField d A B cp cm r (Z+W)=
      spectralRegularField d A B cp cm r Z+spectralRegularField d A B cp cm r W := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralRegularField,Prod.fst_add,Prod.snd_add]
  all_goals ring

theorem spectralRegularField_smul (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (a : ℂ) (Z : E₄) :
    spectralRegularField d A B cp cm r (a • Z)=a • spectralRegularField d A B cp cm r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralRegularField,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingPropagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Propagating the outgoing plane back from a mode-dependent far radius

The ODE is linear on every positive closed annulus. A representation by
the two outgoing columns at one far point therefore holds at the fixed
radius used by the canonical boundary operator.
-/

open Set Filter Topology

namespace DefocusingNLS

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem physicalField_combination (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (a b : ℂ) (Zp Zm : V₄) :
    spectralPhysicalCircularField νp νm eta m q r (a • Zp + b • Zm) =
      a • spectralPhysicalCircularField νp νm eta m q r Zp +
        b • spectralPhysicalCircularField νp νm eta m q r Zm := by
  simp only [spectralPhysicalCircularField_regular, spectralRegularField_add,
    spectralRegularField_smul]

private theorem physicalField_sub (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (Z W : V₄) :
    spectralPhysicalCircularField νp νm eta m q r (Z - W) =
      spectralPhysicalCircularField νp νm eta m q r Z -
        spectralPhysicalCircularField νp νm eta m q r W := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using
    physicalField_combination νp νm eta m q r 1 (-1) Z W

theorem homogeneousPhysicalOutgoingPlane_backward
    (νp νm eta : ℂ) (m : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R T : ℝ) (hR : 0 < R) (hRT : R ≤ T)
    (hQ : ContinuousOn Q (Icc R T))
    (hZ : ∀ r ∈ Icc R T, HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Z r)) r)
    (hZp : ∀ r ∈ Icc R T, HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r)
    (hZm : ∀ r ∈ Icc R T, HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r)
    (c : ℂ × ℂ) (hc : Z T = c.1 • Zp T + c.2 • Zm T) :
    Z R = c.1 • Zp R + c.2 • Zm R := by
  let D := fun r => Z r - (c.1 • Zp r + c.2 • Zm r)
  have hd (r : ℝ) (hr : r ∈ Icc R T) : HasDerivAt D
      (spectralPhysicalCircularField νp νm eta m (Q r) r (D r)) r := by
    apply ((hZ r hr).sub (((hZp r hr).const_smul c.1).add
      ((hZm r hr).const_smul c.2))).congr_deriv
    dsimp only [D]
    rw [physicalField_sub, physicalField_combination]
  obtain ⟨C, hC⟩ := spectralPhysicalCircularField_bounded_on νp νm eta m Q R T hR hQ
  have hzero := spectral_zero_on_annulus D
    (fun r => spectralPhysicalCircularField νp νm eta m (Q r) r (D r)) R T C
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) hd
    (fun r hr => hC r hr (D r)) (by simp only [D, hc, sub_self]) R ⟨le_rfl, hRT⟩
  exact sub_eq_zero.mp hzero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingRadialRows
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The logarithmic derivative-row estimate in physical radius -/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "End" => V →L[ℂ] V

private theorem scalar_iterated_smooth (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) (Ioi 0) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem homogeneousPair_iteratedDeriv (f g : ℝ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    iteratedDeriv n (fun s => (f s, g s)) r = (iteratedDeriv n f r, iteratedDeriv n g r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
      have he : iteratedDeriv n (fun s => (f s, g s)) =ᶠ[𝓝 r]
          (fun s => (iteratedDeriv n f s, iteratedDeriv n g s)) :=
        Filter.mem_of_superset (Ioi_mem_nhds hr) (fun s hs => ih s hs)
      have hfs := scalar_iterated_smooth f hf n
      have hgs := scalar_iterated_smooth g hg n
      have hfd := ((hfs r hr).contDiffAt (Ioi_mem_nhds hr)).differentiableAt
        (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (∞ : WithTop ℕ∞) ≠ 0)
      have hgd := ((hgs r hr).contDiffAt (Ioi_mem_nhds hr)).differentiableAt
        (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (∞ : WithTop ℕ∞) ≠ 0)
      rw [iteratedDeriv_succ, he.deriv_eq]
      simpa only [iteratedDeriv_succ] using (hfd.hasDerivAt.prodMk hgd.hasDerivAt).deriv

theorem homogeneousOutgoingRows_physical_comparison
    (U W : ℝ → V) (T R : ℝ → End) (n : ℕ) (c K M : ℝ)
    (hU : ContDiffOn ℝ ∞ U (Ioi 0)) (hc : 0 < c) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hbound : ∀ r, ‖U r‖ ≤ M)
    (hrow : ∀ᶠ t in atTop, ∀ w : V,
      c * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤ ‖T t w‖)
    (hR : ∀ᶠ t in atTop, ‖R t‖ ≤ K)
    (hid : ∀ᶠ t in atTop,
      homogeneousEulerDeriv (fun s => U (Real.exp s)) (n + 1) t =
        T t (Real.exp t • W (Real.exp t)) + R t (U (Real.exp t))) :
    ∀ᶠ r in atTop, r ^ (2 * (n : ℝ)) * homogeneousPairEnergy (W r) ≤
      (4 / c ^ 2) * homogeneousPairEnergy (iteratedDeriv (n + 1) U r) +
        (4 / c ^ 2) * (K * M) ^ 2 * r ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
  have hall := hrow.and (hR.and hid)
  have hlog := Real.tendsto_log_atTop.eventually hall
  filter_upwards [hlog, eventually_gt_atTop (0 : ℝ)] with r h hr
  have he2 : Real.exp (2 * (n : ℝ) * Real.log r) = r ^ (2 * n) := by
    rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hr]
  have heN : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log r) = r ^ (n + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  have hident := h.2.2
  rw [homogeneousEulerDeriv_physical U hU, heN, Real.exp_log hr] at hident
  apply homogeneousLogRow_energy_comparison (U r) (W r)
    (iteratedDeriv (n + 1) U r) (T (Real.log r)) (R (Real.log r))
    r c K M n hr hc hK hM
  · simpa only [he2, Real.exp_log hr] using h.1 (r • W r)
  · exact hident
  · exact h.2.1
  · exact hbound r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalColumnJets
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact value and derivative maps of the physical outgoing columns -/

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem homogeneousCircularValue_derivatives (νp νm eta q : ℂ) (m : ℕ)
    (Y : ℝ → V₄) (t : ℝ)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm eta m q (Y t)) t) :
    deriv (fun s => (Y s).1.1) t = (Y t).1.2 ∧
      deriv (fun s => (Y s).2.1) t = (Y t).2.2 := by
  have hp := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t hY
  have hm := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t hY
  constructor
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_fst',
      circularLeadingField, circularBoundedField, Prod.fst_add, zero_add]
      using (homogeneousPair_fst_hasDerivAt hp).deriv
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_snd',
      circularLeadingField, circularBoundedField, Prod.snd_add, Prod.fst_add, zero_add]
      using (homogeneousPair_fst_hasDerivAt hm).deriv

theorem homogeneousPhysicalState_pair_derivatives
    (νp νm eta : ℂ) (m : ℕ) (Q : ℂ) (Z : ℝ → V₄) (r : ℝ)
    (hZ : HasDerivAt Z (spectralPhysicalCircularField νp νm eta m Q r (Z r)) r) :
    HasDerivAt (fun s => spectralPhysicalValueMap (Z s))
        (spectralPhysicalDerivativeMap (Z r)) r ∧
      HasDerivAt (fun s => spectralPhysicalDerivativeMap (Z s))
        (-homogeneousRadialDamping r (spectralPhysicalDerivativeMap (Z r)) -
          homogeneousRadialStiffness νp νm eta m Q r (spectralPhysicalValueMap (Z r))) r := by
  have hv := (spectralPhysicalValueMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hZ
  have hd := (spectralPhysicalDerivativeMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hZ
  exact ⟨hv, hd.congr_deriv (homogeneousRadial_acceleration νp νm eta m Q r (Z r))⟩

theorem homogeneousPhysicalColumn_logValue (νp νm : ℂ) (Y : ℝ → V₄) (r : ℝ) :
    spectralPhysicalValueMap (spectralPhysicalPair νp νm Y r) =
      homogeneousPhysicalLogColumn νp νm (fun t => (Y t).1.1)
        (fun t => (Y t).2.1) (Real.log r) := rfl

theorem homogeneousPhysicalColumn_logDerivative
    (νp νm : ℂ) (Y : ℝ → V₄) (r : ℝ)
    (hp : deriv (fun t => (Y t).1.1) (Real.log r) = (Y (Real.log r)).1.2)
    (hm : deriv (fun t => (Y t).2.1) (Real.log r) = (Y (Real.log r)).2.2) :
    spectralPhysicalDerivativeMap (spectralPhysicalPair νp νm Y r) =
      r⁻¹ • homogeneousPhysicalLogDerivativeColumn νp νm
        (fun t => (Y t).1.1) (fun t => (Y t).2.1) (Real.log r) := by
  change (Complex.exp (νp * (Real.log r : ℂ)) / (r : ℂ) *
      (νp * (Y (Real.log r)).1.1 + (Y (Real.log r)).1.2),
    Complex.exp (νm * (Real.log r : ℂ)) / (r : ℂ) *
      (νm * (Y (Real.log r)).2.1 + (Y (Real.log r)).2.2)) = _
  rw [homogeneousPhysicalLogDerivativeColumn, homogeneousDiagonal_apply,
    homogeneousDiagonal_apply]
  apply Prod.ext
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.real_smul, hp, hm, div_eq_mul_inv, Complex.ofReal_inv]
    ring

theorem homogeneousRobin_smul_derivatives (u v du dv : V) (c : ℝ) :
    spectralRobinOperator u v (c • du) (c • dv) = c • spectralRobinOperator u v du dv := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [spectralRobinOperator, ContinuousLinearMap.comp_apply, smul_apply,
    spectralTwoColumns_apply]
  rw [smul_comm _ c du, smul_comm _ c dv, smul_add]

theorem homogeneousPhysicalColumn_robin (νp νm : ℂ) (Yp Ym : ℝ → V₄) (r : ℝ)
    (hpp : deriv (fun t => (Yp t).1.1) (Real.log r) = (Yp (Real.log r)).1.2)
    (hpm : deriv (fun t => (Yp t).2.1) (Real.log r) = (Yp (Real.log r)).2.2)
    (hmp : deriv (fun t => (Ym t).1.1) (Real.log r) = (Ym (Real.log r)).1.2)
    (hmm : deriv (fun t => (Ym t).2.1) (Real.log r) = (Ym (Real.log r)).2.2) :
    spectralRobinOperator
      (spectralPhysicalValueMap (spectralPhysicalPair νp νm Yp r))
      (spectralPhysicalValueMap (spectralPhysicalPair νp νm Ym r))
      (spectralPhysicalDerivativeMap (spectralPhysicalPair νp νm Yp r))
      (spectralPhysicalDerivativeMap (spectralPhysicalPair νp νm Ym r)) =
      r⁻¹ • spectralRobinOperator
        (homogeneousPhysicalLogColumn νp νm (fun t => (Yp t).1.1) (fun t => (Yp t).2.1)
          (Real.log r))
        (homogeneousPhysicalLogColumn νp νm (fun t => (Ym t).1.1) (fun t => (Ym t).2.1)
          (Real.log r))
        (homogeneousPhysicalLogDerivativeColumn νp νm
          (fun t => (Yp t).1.1) (fun t => (Yp t).2.1) (Real.log r))
        (homogeneousPhysicalLogDerivativeColumn νp νm
          (fun t => (Ym t).1.1) (fun t => (Ym t).2.1) (Real.log r)) := by
  rw [homogeneousPhysicalColumn_logValue, homogeneousPhysicalColumn_logValue,
    homogeneousPhysicalColumn_logDerivative νp νm Yp r hpp hpm,
    homogeneousPhysicalColumn_logDerivative νp νm Ym r hmp hmm,
    homogeneousRobin_smul_derivatives]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Selection of the outgoing plane by the top radial derivative -/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DefocusingNLS

local notation "V" => ℂ × ℂ
local notation "V₄" => V × V

theorem homogeneousPhysicalOutgoing_selection
    (νp νm eta : ℂ) (m n : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R₀ L c : ℝ) (hR₀ : 0 < R₀) (hL : Real.log R₀ ≤ L) (hc : 0 < c)
    (hν : νp.re = νm.re)
    (hbeta : -6 ≤ (n : ℝ) - (11 + νp.re))
    (hgap : 0 < ((n + 1 : ℕ) : ℝ) + n - (11 + νp.re))
    (hQ : ContinuousOn Q (Ici R₀))
    (hZ : ∀ r, R₀ ≤ r → HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Z r)) r)
    (hZp : ∀ r, R₀ ≤ r → HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r)
    (hZm : ∀ r, R₀ ≤ r → HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r)
    (hU : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (Z r)) (Ioi 0))
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖spectralPhysicalValueMap (Z r)‖ ≤ M)
    (hL2p : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (n + 1) (fun s => spectralPhysicalValueMap (Z s)) r).1‖ ^ 2) (Ioi 0))
    (hL2m : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (n + 1) (fun s => spectralPhysicalValueMap (Z s)) r).2‖ ^ 2) (Ioi 0))
    (hB : ContDiffOn ℝ ∞ homogeneousLogRadialDamping (Ioi L))
    (hC : ContDiffOn ℝ ∞
      (homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))) (Ioi L))
    (hrow : ∀ᶠ t in atTop, ∀ w : V,
      c * Real.exp (2 * (n : ℝ) * t) * ‖w‖ ≤
      ‖(homogeneousEulerRows homogeneousLogRadialDamping
        (homogeneousLogRadialStiffness νp νm eta m (fun s => Q (Real.exp s)))
        (n + 1)).2 t w‖)
    (hrem : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      spectralValueDet (spectralPhysicalValueMap (Zp (Real.exp t)))
        (spectralPhysicalValueMap (Zm (Real.exp t))) ≠ 0 ∧
      ‖spectralTwoColumns
        (homogeneousEulerDeriv (fun s => spectralPhysicalValueMap (Zp (Real.exp s))) (n + 1) t)
        (homogeneousEulerDeriv (fun s => spectralPhysicalValueMap (Zm (Real.exp s))) (n + 1) t) *
        spectralValueInverse (spectralPhysicalValueMap (Zp (Real.exp t)))
          (spectralPhysicalValueMap (Zm (Real.exp t)))‖ ≤ K)
    (herr : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖spectralJetRobin (Zp r) (Zm r) - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3)
    (R : ℝ) (hR : R₀ ≤ R) :
    ∃ a : V, Z R = a.1 • Zp R + a.2 • Zm R := by
  let U := fun r => spectralPhysicalValueMap (Z r)
  let Vd := fun r => spectralPhysicalDerivativeMap (Z r)
  let A := fun r => spectralJetRobin (Zp r) (Zm r)
  let W := homogeneousRadialDefect A U Vd
  let logU := fun t => U (Real.exp t)
  let logV := fun t => Real.exp t • Vd (Real.exp t)
  let up := fun t => spectralPhysicalValueMap (Zp (Real.exp t))
  let um := fun t => spectralPhysicalValueMap (Zm (Real.exp t))
  let dp := fun t => Real.exp t • spectralPhysicalDerivativeMap (Zp (Real.exp t))
  let dm := fun t => Real.exp t • spectralPhysicalDerivativeMap (Zm (Real.exp t))
  let C := homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))
  have hrad (t : ℝ) (ht : L < t) : R₀ ≤ Real.exp t := by
    rw [← Real.exp_log hR₀]
    exact Real.exp_le_exp.mpr (hL.trans ht.le)
  have hlogs (S : ℝ → V₄)
      (hS : ∀ r, R₀ ≤ r → HasDerivAt S
        (spectralPhysicalCircularField νp νm eta m (Q r) r (S r)) r)
      (t : ℝ) (ht : L < t) :=
    homogeneousPhysicalRadial_logEquation νp νm eta m Q
      (fun r => spectralPhysicalValueMap (S r))
      (fun r => spectralPhysicalDerivativeMap (S r)) t
      (homogeneousPhysicalState_pair_derivatives νp νm eta m _ S _ (hS _ (hrad t ht))).1
      (homogeneousPhysicalState_pair_derivatives νp νm eta m _ S _ (hS _ (hrad t ht))).2
  have hAscale (t : ℝ) : spectralRobinOperator (up t) (um t) (dp t) (dm t) =
      Real.exp t • A (Real.exp t) :=
    homogeneousRobin_smul_derivatives _ _ _ _ _
  obtain ⟨K, hK, hremK⟩ := hrem
  obtain ⟨M, hM, hMbound⟩ := hbounded
  let T := (homogeneousEulerRows homogeneousLogRadialDamping C (n + 1)).2
  let Rem := fun t => spectralTwoColumns (homogeneousEulerDeriv up (n + 1) t)
    (homogeneousEulerDeriv um (n + 1) t) * spectralValueInverse (up t) (um t)
  have hid : ∀ᶠ t in atTop, homogeneousEulerDeriv logU (n + 1) t =
      T t (Real.exp t • W (Real.exp t)) + Rem t (U (Real.exp t)) := by
    filter_upwards [hremK, eventually_gt_atTop L] with t ht hLt
    have hh := homogeneousEulerRows_defect_identity homogeneousLogRadialDamping C
      up um dp dm logU logV L hB hC
      (fun t ht => (hlogs Zp hZp t ht).1) (fun t ht => (hlogs Zm hZm t ht).1)
      (fun t ht => (hlogs Zp hZp t ht).2) (fun t ht => (hlogs Zm hZm t ht).2)
      (fun t ht => (hlogs Z hZ t ht).1) (fun t ht => (hlogs Z hZ t ht).2)
      (n + 1) t hLt ht.1
    have hw : logV t - spectralRobinOperator (up t) (um t) (dp t) (dm t) (logU t) =
        Real.exp t • W (Real.exp t) := by
      rw [hAscale]
      simp only [logV, logU, W, homogeneousRadialDefect, smul_apply, smul_sub]
    simpa only [hw] using hh
  have hcomp := homogeneousOutgoingRows_physical_comparison U W T Rem n c K M
    hU hc hK hM hMbound hrow (hremK.mono fun _ h => h.2) hid
  have hd : ∀ᶠ r in atTop, spectralValueDet (spectralPhysicalValueMap (Zp r))
      (spectralPhysicalValueMap (Zm r)) ≠ 0 := by
    filter_upwards [Real.tendsto_log_atTop.eventually hremK,
      eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.exp_log hr0] using hr.1
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hd
  let R₂ := max R₀ R₁
  have hW (r : ℝ) (hr : R₂ ≤ r) : HasDerivAt W
      (-(homogeneousRadialDamping r + A r) (W r)) r := by
    have hr₀ := (le_max_left R₀ R₁).trans hr
    have hp := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Zp r (hZp r hr₀)
    have hm := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Zm r (hZm r hr₀)
    have hu := homogeneousPhysicalState_pair_derivatives νp νm eta m _ Z r (hZ r hr₀)
    exact homogeneousRadialDefect_from_columns _ _ _ _ _ _ U Vd r hp.1 hm.1 hp.2 hm.2
      (hR₁ r ((le_max_right R₀ R₁).trans hr)) hu.1 hu.2
  have hwzero := homogeneousOutgoingDefect_eventually_zero νp νm hν A W
    (fun r => (iteratedDeriv (n + 1) U r).1)
    (fun r => (iteratedDeriv (n + 1) U r).2) R₂ n (4 / c ^ 2)
    ((4 / c ^ 2) * (K * M) ^ 2) (n + 1)
    (hR₀.trans_le (le_max_left _ _)) (by positivity) hbeta hgap hW herr hcomp
    (hL2p.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R₂)))
    (hL2m.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R₂)))
  have hout : ∀ᶠ r in atTop, ∃ a : V, Z r = a.1 • Zp r + a.2 • Zm r := by
    filter_upwards [hwzero, hd] with r hw hd'
    apply (spectralJetRobin_plane _ _ _ hd').1
    exact sub_eq_zero.mp hw
  obtain ⟨T', ⟨a, ha⟩, hT'⟩ := (hout.and (eventually_ge_atTop R)).exists
  refine ⟨a, homogeneousPhysicalOutgoingPlane_backward νp νm eta m Q Z Zp Zm R T'
    (hR₀.trans_le hR) hT' ?_ ?_ ?_ ?_ a ha⟩
  · exact hQ.mono (fun _ hr => hR.trans hr.1)
  · exact fun _ hr => hZ _ (hR.trans hr.1)
  · exact fun _ hr => hZp _ (hR.trans hr.1)
  · exact fun _ hr => hZm _ (hR.trans hr.1)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalProfile
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical odd-power profile supplies the exact coefficient scaling identity. -/

namespace DefocusingNLS

theorem spectralPhysicalFactor_scale (m : ℕ) (hm : 0 < m) (b r : ℝ) (hr : 0 < r) :
    (Complex.exp ((-1/(m : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))*
      star (Complex.exp ((-1/(m : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))))^m=
      1/(r : ℂ)^2 := by
  let A := Complex.exp ((-1/(m : ℂ)+2*Complex.I*(b : ℂ))*(Real.log r : ℂ))
  change (A*star A)^m=1/(r : ℂ)^2
  rw [Complex.star_def,Complex.mul_conj']
  norm_cast
  rw [← pow_mul]
  change ‖A‖^(2*m)=1/r^2
  rw [radialPhysicalFactor_norm_power m hm b r hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMatchedOutgoing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual weighted-L² eigenchannels belong to the canonical outgoing plane -/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "V" => ℂ × ℂ
local notation "V₄" => V × V
local notation "End" => V →L[ℂ] V

theorem homogeneous_matched_pair_canonical_span
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hhalf : -(1 / 32 : ℝ) ≤ lam.re)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) eta lam f g)
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f r, g r)‖ ≤ M)
    (hL2f : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2) (Ioi 0))
    (hL2g : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2) (Ioi 0))
    (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    (R : ℝ) (hR : innerBoundaryRadius < R) :
    ∃ a : V, harmonicRadialState f g R =
      a.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) R +
      a.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) R := by
  let m := n + radialInnerShootingThreshold
  let ν := radialShootingNu m z
  let νp := ν - 2 * lam
  let νm := star ν - 2 * lam
  let b := radialShootingB (profileMatchingParameter z)
  let q := fun t => (radialExteriorCanonical ν m (radialShootingM z)
    (Real.log innerBoundaryRadius) t).1
  let Q := fun r => Complex.exp (ν * (Real.log r : ℂ)) * q (Real.log r)
  let Zp := spectralPhysicalPair νp νm (Yp lam)
  let Zm := spectralPhysicalPair νp νm (Ym lam)
  let k := N - 1
  let R₀ := (innerBoundaryRadius + R) / 2
  have hm : 1 ≤ m := by
    exact Nat.one_le_iff_ne_zero.mpr (radialShootingInner_power_pos n
      (profileMatchingParameter z)).ne'
  have hkn : k + 1 = N := by dsimp only [k]; omega
  have hinner : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
  have hR₀ : 0 < R₀ := by dsimp only [R₀] <;> linarith
  have hinner₀ : innerBoundaryRadius < R₀ := by dsimp only [R₀] <;> linarith
  have h₀R : R₀ ≤ R := by dsimp only [R₀] <;> linarith
  have hνform : ν = -1 / (m : ℂ) + 2 * Complex.I * (b : ℂ) := by
    dsimp only [ν, b, m]
    unfold radialShootingNu radialShootingQ
    ring
  have hνphysical : ν = -2 * (radialShootingA n : ℂ) + 2 * Complex.I * (b : ℂ) :=
    radialShootingNu_physical n z
  have hνre : ν.re = -2 * radialShootingA n := by
    rw [hνphysical]
    simp [Complex.mul_re, Complex.mul_im]
  have hsame : νp.re = νm.re := by simp [νp, νm, Complex.sub_re]
  have hνweight : 2 * (m : ℝ) * ν.re = -2 := by
    rw [hνre]
    have ha := radialShootingA_power n (profileMatchingParameter z)
    change 2 * radialShootingA n * (m : ℝ) = 1 at ha
    nlinarith
  have hQeq (r : ℝ) (hr : R₀ ≤ r) : Q r = radialMatchedProfile n z r := by
    have hri : innerBoundaryRadius < r := hinner₀.trans_le hr
    simp only [radialMatchedProfile, ite_eq_right hri.not_ge,
      radialShootingExteriorProfile, radialPhysicalExterior, Q, q, ν, m]
  have hQlog (t : ℝ) : Q (Real.exp t) = Complex.exp (ν * (t : ℂ)) * q t := by
    simp only [Q, Real.log_exp]
  have hZ (r : ℝ) (hr : R₀ ≤ r) : HasDerivAt (harmonicRadialState f g)
      (spectralPhysicalCircularField νp νm eta m (Q r) r (harmonicRadialState f g r)) r := by
    have hh := harmonicRadialState_hasDerivAt (radialShootingA n) b m
      (radialMatchedProfile n z) f g eta lam hf hg he r (hR₀.trans_le hr)
    have hs : star ν = -2 * (radialShootingA n : ℂ) - 2 * Complex.I * (b : ℂ) := by
      rw [hνphysical]
      simp only [star_add, star_mul, star_ofNat, star_neg, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    dsimp only [νp, νm]
    rw [hs, hνphysical, hQeq r hr]
    exact hh
  have hZp : ∀ r, R₀ ≤ r → HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zp r)) r := by
    intro r hr
    have hh := spectralPhysicalPair_hasDerivAt ν lam eta m hm q (Yp lam) r (hR₀.trans_le hr)
    apply hh
    · rw [hνform]
      exact spectralPhysicalFactor_scale m (by omega) b r (hR₀.trans_le hr)
    · exact hYp.1 lam (Real.log r) (Real.log_nonneg
        (le_trans (by linarith [innerBoundaryRadius_bounds.1]) (hinner₀.le.trans hr)))
  have hZm : ∀ r, R₀ ≤ r → HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q r) r (Zm r)) r := by
    intro r hr
    apply spectralPhysicalPair_hasDerivAt ν lam eta m hm q (Ym lam) r (hR₀.trans_le hr)
    · rw [hνform]
      exact spectralPhysicalFactor_scale m (by omega) b r (hR₀.trans_le hr)
    · exact hYm.1 lam (Real.log r) (Real.log_nonneg
        (le_trans (by linarith [innerBoundaryRadius_bounds.1]) (hinner₀.le.trans hr)))
  obtain ⟨hfs, hgs⟩ := harmonicRadialEigenpair_contDiffOn (radialShootingA n) b m
    (radialMatchedProfile n z) f g eta lam hf hg he 0 le_rfl
    (radialMatchedProfile_contDiffOn n z hX hz)
  have hUs : ContDiffOn ℝ ∞ (fun r => spectralPhysicalValueMap (harmonicRadialState f g r))
      (Ioi 0) := hfs.prodMk hgs
  have hL2p : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (k + 1) (fun s => spectralPhysicalValueMap (harmonicRadialState f g s)) r).1‖ ^ 2)
      (Ioi 0) := by
    apply hL2f.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2 =
      r ^ 11 * ‖(iteratedDeriv (k + 1) (fun s => (f s, g s)) r).1‖ ^ 2
    rw [homogeneousPair_iteratedDeriv f g hfs hgs (k + 1) r hr, hkn]
  have hL2m : IntegrableOn (fun r => r ^ 11 *
      ‖(iteratedDeriv (k + 1) (fun s => spectralPhysicalValueMap (harmonicRadialState f g s)) r).2‖ ^ 2)
      (Ioi 0) := by
    apply hL2g.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2 =
      r ^ 11 * ‖(iteratedDeriv (k + 1) (fun s => (f s, g s)) r).2‖ ^ 2
    rw [homogeneousPair_iteratedDeriv f g hfs hgs (k + 1) r hr, hkn]
  let C := homogeneousLogRadialStiffness νp νm eta m (fun t => Q (Real.exp t))
  have hCeq : C = homogeneousLogRadialStiffness νp νm eta m
      (fun t => Complex.exp (ν * (t : ℂ)) * q t) := by
    dsimp only [C]
    congr 1
    exact funext hQlog
  have hCb := homogeneousLogRadialStiffness_bound νp νm eta m hm ν.re hνweight _
    (homogeneousPhysicalProfile_logJetBound ν q
      (radialExteriorCanonical_logJetBound ν (radialShootingM z) m
        (Real.log innerBoundaryRadius) hX (radialShootingM_ne_zero z)))
  obtain ⟨LC, hCs⟩ := hCb.smooth
  obtain ⟨LB, hBs⟩ := (((HasLogJetBound.const (10 : End)).mono (by norm_num : (0 : ℝ) ≤ 2)).add
    (HasLogJetBound.exponential 2 homogeneousLogFastDiagonal)).smooth
  let L := max (max LC LB) (Real.log R₀)
  have hB : ContDiffOn ℝ ∞ homogeneousLogRadialDamping (Ioi L) := by
    exact hBs.mono (Ioi_subset_Ioi ((le_max_right LC LB).trans (le_max_left _ _)))
  have hC : ContDiffOn ℝ ∞ C (Ioi L) := by
    rw [hCeq]
    exact hCs.mono (Ioi_subset_Ioi ((le_max_left LC LB).trans (le_max_left _ _)))
  have hrow := homogeneousCanonicalEulerRows_norm_lower ν νp νm eta (radialShootingM z)
    m k hm hνweight (Real.log innerBoundaryRadius) hX (radialShootingM_ne_zero z)
  rw [← hCeq] at hrow
  have hest := homogeneous_canonical_outgoing_log_estimates ν νp νm eta (radialShootingM z)
    m (Real.log innerBoundaryRadius) hX hsame (Yp lam) (Ym lam)
    (hYp.1 lam) (hYm.1 lam) (hYp.2.1 lam) (hYm.2.1 lam)
    (hYp.2.2.2 lam) (hYm.2.2.2 lam)
  let Fp := homogeneousPhysicalLogColumn νp νm (fun t => (Yp lam t).1.1)
    (fun t => (Yp lam t).2.1)
  let Fm := homogeneousPhysicalLogColumn νp νm (fun t => (Ym lam t).1.1)
    (fun t => (Ym lam t).2.1)
  have hvalp : (fun t => spectralPhysicalValueMap (Zp (Real.exp t))) = Fp := by
    funext t
    simp only [Zp, homogeneousPhysicalColumn_logValue, Real.log_exp, Fp]
  have hvalm : (fun t => spectralPhysicalValueMap (Zm (Real.exp t))) = Fm := by
    funext t
    simp only [Zm, homogeneousPhysicalColumn_logValue, Real.log_exp, Fm]
  dsimp only [Fp] at hvalp
  dsimp only [Fm] at hvalm
  have hrem := hest.1 (k + 1)
  rw [← hvalp, ← hvalm] at hrem
  obtain ⟨M, hM, hMb⟩ := hest.2
  have hscaled := homogeneousLogRobin_error_to_radial _ (homogeneousDiagonal νp νm) M hMb
  have herr : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ r in atTop,
      ‖spectralJetRobin (Zp r) (Zm r) - r⁻¹ • homogeneousDiagonal νp νm‖ ≤ M / r ^ 3 := by
    refine ⟨M, hM, ?_⟩
    filter_upwards [hscaled, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    have hp := homogeneousCircularValue_derivatives νp νm eta (q (Real.log r)) m
      (Yp lam) (Real.log r) (hYp.1 lam (Real.log r) (Real.log_nonneg hr1))
    have hm' := homogeneousCircularValue_derivatives νp νm eta (q (Real.log r)) m
      (Ym lam) (Real.log r) (hYm.1 lam (Real.log r) (Real.log_nonneg hr1))
    rw [spectralJetRobin, homogeneousPhysicalColumn_robin νp νm (Yp lam) (Ym lam)
      r hp.1 hp.2 hm'.1 hm'.2]
    exact hr
  have hbeta : -6 < (k : ℝ) - (11 + νp.re) := by
    have hh := fast_derivative_exponent (radialShootingA n) lam.re N
      (by unfold radialShootingA; positivity) hhalf hN
    have hkreal : (k : ℝ) + 1 = N := by exact_mod_cast hkn
    have hre : νp.re = -2 * radialShootingA n - 2 * lam.re := by
      change (ν - 2 * lam).re = _
      rw [Complex.sub_re, Complex.mul_re, hνre]
      norm_num
    rw [hre]
    linarith
  apply homogeneousPhysicalOutgoing_selection νp νm eta m k Q
    (harmonicRadialState f g) Zp Zm R₀ L ((1 / 2 : ℝ) ^ k / 2)
    hR₀ (le_max_right _ _) (by positivity) hsame hbeta.le
    (by have hk7 : (7 : ℝ) ≤ N := by exact_mod_cast hN
        have hkreal : (k : ℝ) + 1 = N := by exact_mod_cast hkn
        push_cast
        linarith) _ hZ hZp hZm hUs hbounded hL2p hL2m hB hC hrow hrem herr R h₀R
  exact (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
    (fun _ hr => hR₀.trans_le hr) |>.congr (fun r hr => hQeq r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOutgoingTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A fixed outgoing combination on the entire far tail -/

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem outgoingTail_field_sub (νp νm eta : ℂ) (m : ℕ) (q : ℂ)
    (r : ℝ) (Z W : V₄) :
    spectralPhysicalCircularField νp νm eta m q r (Z - W) =
      spectralPhysicalCircularField νp νm eta m q r Z -
        spectralPhysicalCircularField νp νm eta m q r W := by
  have h := show spectralPhysicalCircularField νp νm eta m q r (1 • Z + (-1 : ℂ) • W) =
      (1 : ℂ) • spectralPhysicalCircularField νp νm eta m q r Z +
        (-1 : ℂ) • spectralPhysicalCircularField νp νm eta m q r W by
    simp only [spectralPhysicalCircularField_regular, spectralRegularField_add,
      spectralRegularField_smul, one_smul]
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using h

theorem homogeneousPhysicalOutgoingPlane_forward
    (νp νm eta : ℂ) (m : ℕ) (Q : ℝ → ℂ) (Z Zp Zm : ℝ → V₄)
    (R r : ℝ) (hR : 0 < R) (hr : R ≤ r)
    (hQ : ContinuousOn Q (Icc R r))
    (hZ : ∀ t ∈ Icc R r, HasDerivAt Z
      (spectralPhysicalCircularField νp νm eta m (Q t) t (Z t)) t)
    (hZp : ∀ t ∈ Icc R r, HasDerivAt Zp
      (spectralPhysicalCircularField νp νm eta m (Q t) t (Zp t)) t)
    (hZm : ∀ t ∈ Icc R r, HasDerivAt Zm
      (spectralPhysicalCircularField νp νm eta m (Q t) t (Zm t)) t)
    (c : ℂ × ℂ) (hc : Z R = c.1 • Zp R + c.2 • Zm R) :
    Z r = c.1 • Zp r + c.2 • Zm r := by
  let D := fun t => Z t - (c.1 • Zp t + c.2 • Zm t)
  have hd (t : ℝ) (ht : t ∈ Icc R r) : HasDerivAt D
      (spectralPhysicalCircularField νp νm eta m (Q t) t (D t)) t := by
    apply ((hZ t ht).sub (((hZp t ht).const_smul c.1).add
      ((hZm t ht).const_smul c.2))).congr_deriv
    dsimp only [D]
    rw [outgoingTail_field_sub]
    simp only [spectralPhysicalCircularField_regular, spectralRegularField_add,
      spectralRegularField_smul]
  obtain ⟨C, hC⟩ := spectralPhysicalCircularField_bounded_on νp νm eta m Q R r hR hQ
  have hz : D R = 0 := by simp only [D, hc, sub_self]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hz
    (fun t ht => hC t ⟨ht.1, ht.2.le⟩ (D t)) r ⟨hr, le_rfl⟩
  exact sub_eq_zero.mp hzero

theorem homogeneous_matched_canonicalColumn_derivative
    (n : ℕ) (z : ProfileMatchingBall) (eta lam : ℂ) (c : ℂ × ℂ)
    (Y : ℂ → ℝ → V₄)
    (hY : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) c Y)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let ν := radialShootingNu (n + radialInnerShootingThreshold) z
    HasDerivAt (spectralPhysicalPair (ν - 2 * lam) (star ν - 2 * lam) (Y lam))
      (spectralPhysicalCircularField (ν - 2 * lam) (star ν - 2 * lam) eta
        (n + radialInnerShootingThreshold) (radialMatchedProfile n z r) r
        (spectralPhysicalPair (ν - 2 * lam) (star ν - 2 * lam) (Y lam) r)) r := by
  intro ν
  have hr0 : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hm := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hν : ν = -1 / ((n + radialInnerShootingThreshold : ℕ) : ℂ) +
      2 * Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ) := by
    dsimp only [ν]
    unfold radialShootingNu radialShootingQ
    ring
  have h := spectralPhysicalPair_hasDerivAt ν lam eta (n + radialInnerShootingThreshold)
    (by omega) (fun t => (radialExteriorCanonical ν (n + radialInnerShootingThreshold)
      (radialShootingM z) (Real.log innerBoundaryRadius) t).1) (Y lam) r hr0
    (by rw [hν]; exact spectralPhysicalFactor_scale _ hm _ r hr0)
    (hY.1 lam (Real.log r) (Real.log_nonneg (by linarith [innerBoundaryRadius_bounds.1])))
  simpa only [radialMatchedProfile, ite_eq_right hr.not_ge,
    radialShootingExteriorProfile, radialPhysicalExterior] using h

theorem homogeneous_matched_pair_canonical_tail
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hhalf : -(1 / 32 : ℝ) ≤ lam.re)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) eta lam f g)
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(f r, g r)‖ ≤ M)
    (hL2f : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N f r‖ ^ 2) (Ioi 0))
    (hL2g : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N g r‖ ^ 2) (Ioi 0))
    (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
 :
    ∃ c : ℂ × ℂ, ∃ R₀ : ℝ, innerBoundaryRadius < R₀ ∧ ∀ r, R₀ ≤ r →
      harmonicRadialState f g r =
        c.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
          (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) r +
        c.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
          (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) r := by
  let R₀ := innerBoundaryRadius + 1
  have hi : innerBoundaryRadius < R₀ := by dsimp only [R₀] <;> linarith
  have hR₀ : 0 < R₀ := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hi
  obtain ⟨c, hc⟩ := homogeneous_matched_pair_canonical_span n z hX hz eta N hN lam hhalf
    f g hf hg he hbounded hL2f hL2g Yp Ym hYp hYm R₀ hi
  refine ⟨c, R₀, hi, ?_⟩
  intro r hr
  let ν := radialShootingNu (n + radialInnerShootingThreshold) z
  have hν : -2 * (radialShootingA n : ℂ) +
      2 * Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ) = ν :=
    (radialShootingNu_physical n z).symm
  have hνm : -2 * (radialShootingA n : ℂ) -
      2 * Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ) = star ν := by
    rw [← hν]
    simp only [star_add, star_mul, star_neg, star_ofNat, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  apply homogeneousPhysicalOutgoingPlane_forward (ν - 2 * lam) (star ν - 2 * lam) eta
    (n + radialInnerShootingThreshold) (radialMatchedProfile n z)
    (harmonicRadialState f g) _ _ R₀ r hR₀ hr
  · exact (radialMatchedProfile_contDiffOn n z hX hz).continuousOn.mono
      (fun _ ht => hR₀.trans_le ht.1)
  · intro t ht
    simpa only [hν, hνm] using harmonicRadialState_hasDerivAt (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) f g eta lam hf hg he t (hR₀.trans_le ht.1)
  · exact fun t ht => homogeneous_matched_canonicalColumn_derivative n z eta lam (1, 0)
      Yp hYp t (hi.trans_le ht.1)
  · exact fun t ht => homogeneous_matched_canonicalColumn_derivative n z eta lam (0, 1)
      Ym hYm t (hi.trans_le ht.1)
  · exact hc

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightComparison
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform comparison of the actual mass weight with the Japanese-bracket weight. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radial_bracket_weight_comparison (s α : ℝ) (hs : 1 ≤ s)
    (hα : α ∈ Icc 0 2) :
    (1+s)^(-α) ≤ s^(-α) ∧ s^(-α) ≤ 4*(1+s)^(-α) := by
  have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  refine ⟨Real.rpow_le_rpow_of_nonpos hsp (by linarith) (neg_nonpos.mpr hα.1),?_⟩
  have htwo : (2 : ℝ)^α ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα.2
    norm_num [Real.rpow_ofNat] at hh
    exact hh
  have hm : (2*s)^(-α) ≤ (1+s)^(-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hα.1)
  calc
    s^(-α)=2^α*(2*s)^(-α) := by
      rw [Real.mul_rpow (by norm_num) hsp.le,← mul_assoc,← Real.rpow_add (by norm_num)]
      simp
    _ ≤ 4*(1+s)^(-α) := mul_le_mul htwo hm (Real.rpow_nonneg (by positivity) _) (by norm_num)

theorem radialMatched_exterior_weight (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let m := n+radialInnerShootingThreshold
    let Z := radialExteriorCanonical (radialShootingNu m z) m (radialShootingM z)
      (Real.log innerBoundaryRadius)
    ‖radialMatchedProfile n z r‖^2=(r^2)^(-2*radialShootingA n)*‖(Z (Real.log r)).1‖^2 := by
  intro m Z
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hν : (radialShootingNu m z).re= -2*radialShootingA n := by
    change (radialShootingNu (n+radialInnerShootingThreshold) z).re= -2*radialShootingA n
    rw [radialShootingNu_physical]
    simp [Complex.mul_re,Complex.mul_im]
  have hv : ‖radialMatchedProfile n z r‖=r^(-2*radialShootingA n)*‖(Z (Real.log r)).1‖ := by
    simp only [radialMatchedProfile,ite_eq_right hr.not_ge,radialShootingExteriorProfile,
      radialPhysicalExterior,norm_mul,radialPhysicalFactor_norm _ _ hrp]
    change r^(radialShootingNu m z).re*‖(Z (Real.log r)).1‖=_
    rw [hν]
  have hp : (r^(-2*radialShootingA n))^2=(r^2)^(-2*radialShootingA n) := by
    rw [← Real.rpow_mul_natCast hrp.le _ 2,← Real.rpow_natCast_mul hrp.le 2 _]
    congr 1
    ring
  rw [hv,mul_pow,hp]

theorem radialMatched_uniform_weight_comparison :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ r : ℝ, 0 ≤ r →
        c*(1+r^2)^(-2*radialShootingA n) ≤ ‖radialMatchedProfile n z r‖^2 ∧
        ‖radialMatchedProfile n z r‖^2 ≤ 144*(1+r^2)^(-2*radialShootingA n) := by
  obtain ⟨κ,ρ,hκ,hρ,hann⟩ := radialShooting_uniform_annulus
  refine ⟨min (κ^2) ((999/1000 : ℝ)^2),lt_min (sq_pos_of_pos hκ) (by norm_num),?_⟩
  let N := fun n : ℕ => n+radialInnerShootingThreshold
  have hN : StrictMono N := fun _ _ hij => Nat.add_lt_add_right hij _
  filter_upwards [hN.tendsto_atTop.eventually hann] with n hn z r hr
  have ha := radialShootingA_bounds n (profileMatchingParameter z)
  have hα : 2*radialShootingA n ∈ Icc (0 : ℝ) 2 := ⟨by linarith,by linarith⟩
  have hw0 : 0 ≤ (1+r^2)^(-2*radialShootingA n) := Real.rpow_nonneg (by positivity) _
  by_cases hi : r ≤ innerBoundaryRadius
  · have hA := (radialMatchedAmplitude_inner_bounds n z r ⟨hr,hi⟩).1
    have hAsq : (999/1000 : ℝ)^2 ≤ ‖radialMatchedProfile n z r‖^2 :=
      (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hA.1
    have hAsq1 : ‖radialMatchedProfile n z r‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hA.2
    have hw1 : (1+r^2)^(-2*radialShootingA n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by linarith)
    have hsize : 1+r^2 ≤ 12 := by
      have hh := innerBoundaryRadius_bounds.2
      have hs := (sq_le_sq₀ hr (le_trans hr hi)).mpr hi
      nlinarith
    have hwl : (1/144 : ℝ) ≤ (1+r^2)^(-2*radialShootingA n) := by
      have h1 : (12 : ℝ)^(-2 : ℝ) ≤ (1+r^2)^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsize (by norm_num)
      have h2 : (1+r^2)^(-2 : ℝ) ≤ (1+r^2)^(-2*radialShootingA n) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg r]) (by linarith)
      norm_num at h1 h2
      simpa only [neg_mul] using h1.trans h2
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hw0).trans
        ((mul_le_of_le_one_right (sq_nonneg _) hw1).trans hAsq)
    · nlinarith
  · have hrb : innerBoundaryRadius < r := lt_of_not_ge hi
    have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hrb
    have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
    have hf := hn z (Real.log r) (Real.log_le_log
      (by linarith [innerBoundaryRadius_bounds.1]) hrb.le)
    have hw := radial_bracket_weight_comparison (r^2) (2*radialShootingA n) hr2 hα
    simp only [← neg_mul] at hw
    have hflo : κ^2 ≤ ‖(radialExteriorCanonical (radialShootingNu (N n) z) (N n)
        (radialShootingM z) (Real.log innerBoundaryRadius) (Real.log r)).1‖^2 :=
      (sq_le_sq₀ hκ.le (norm_nonneg _)).mpr hf.1
    have hfhi : ‖(radialExteriorCanonical (radialShootingNu (N n) z) (N n)
        (radialShootingM z) (Real.log innerBoundaryRadius) (Real.log r)).1‖^2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (hf.2.trans hρ.le)
    rw [radialMatched_exterior_weight n z r hrb]
    constructor
    · calc
        _ ≤ κ^2*(1+r^2)^(-2*radialShootingA n) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
        _ ≤ (r^2)^(-2*radialShootingA n)*κ^2 := by
          nlinarith [mul_le_mul_of_nonneg_right hw.1 (sq_nonneg κ)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hflo (Real.rpow_nonneg (sq_nonneg _) _)
    · have hh := mul_le_of_le_one_right (Real.rpow_nonneg (sq_nonneg r) (-2*radialShootingA n)) hfhi
      exact hh.trans (hw.2.trans (by nlinarith))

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

theorem radialMatched_pressure_form_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ r : ℝ, 0 ≤ r →
        r^2*(radialVelocity (6-2*radialShootingA n)
          (fun t => ‖radialMatchedProfile n z t‖) r*
          deriv (fun t => ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/
            radialShootingA n) r) ≤
        ε*(r^2*(‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
          radialShootingA n)+1) := by
  have ht : ∀ᶠ n in atTop, 1600*radialShootingA n < ε := by
    have h : Tendsto (fun n => 1600*radialShootingA n) atTop (nhds 0) := by
      simpa only [mul_zero] using radialShootingA_tendsto_zero.const_mul 1600
    exact h.eventually (gt_mem_nhds hε)
  filter_upwards [ht,radialMatched_exterior_pressure_transport_small ε hε]
    with n hn he z hX hz r hr
  let V : ℝ → ℝ := fun t =>
    ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/radialShootingA n
  let w := radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖)
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have hV : 0 ≤ V r := div_nonneg (by positivity) ha.le
  change r^2*(w r*deriv V r) ≤ ε*(r^2*V r+1)
  by_cases hi : r ≤ innerBoundaryRadius
  · have hh := radialMatchedInnerPressure_transport n z hX hz r ⟨hr,hi⟩
    have hp : ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))=
        radialShootingA n*V r := by
      dsimp [V]
      field_simp
    change w r*deriv V r ≤ 1600*‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) at hh
    rw [hp] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg r)
    have hc := mul_le_mul_of_nonneg_right hn.le (mul_nonneg (sq_nonneg r) hV)
    nlinarith
  · have hh := he z hX hz r (lt_of_not_ge hi)
    change r^2*|w r*deriv V r| < ε at hh
    have habs := mul_le_mul_of_nonneg_left (le_abs_self (w r*deriv V r)) (sq_nonneg r)
    have hp := mul_nonneg (sq_nonneg r) hV
    nlinarith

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

theorem radialMatchedPressureTransport_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (fun r => radialVelocity (6-2*radialShootingA n)
      (fun t => ‖radialMatchedProfile n z t‖) r*
      deriv (fun t => ‖radialMatchedProfile n z t‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n) r) (Icc 0 R) := by
  let Q := radialMatchedProfile n z
  have hQ : Continuous Q := (radialMatchedProfile_differentiable n z hX hz).continuous
  have hW : ContinuousOn (radialVelocity (6-2*radialShootingA n) (fun t => ‖Q t‖))
      (Icc 0 R) := by
    have hn : ∀ r ∈ Icc 0 R, (‖Q r‖^2 : ℝ)≠0 := fun r hr =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.1))
    have hA := continuous_radialAverage (fun r => ‖Q r‖^2) (hQ.norm.pow 2)
    exact continuous_id.continuousOn.mul
      ((continuous_const.mul hA).continuousOn.div (hQ.norm.pow 2).continuousOn hn)
  exact hW.mul (radialPressure_deriv_continuousOn _ _ R Q hQ.continuousOn
    (radialMatchedProfile_derivative_continuousOn n z hX hz R)
    (fun r _ => radialMatchedProfile_differentiable n z hX hz r))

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

theorem radialMassSlope_logarithmic (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (r : ℝ) (hr : 0 < r) :
    radialMassSlope n z r=
      (11/r+2*(deriv (radialMatchedProfile n z) r/radialMatchedProfile n z r).re)*
        radialMassDensity n z r := by
  have hN := (Complex.normSq_pos.mpr (radialMatchedProfile_ne_zero n z hX r hr.le)).ne'
  rw [complex_logDerivative_re]
  unfold radialMassSlope radialMassDensity
  simp only [Complex.sq_norm]
  field_simp [hr.ne',hN]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGreenEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialMassLaplacian_logarithmic (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
    radialMassLaplacian n z f r=radialMassDensity n z r*
      (-deriv (deriv f) r-(11/r+2*(deriv (radialMatchedProfile n z) r/
        radialMatchedProfile n z r).re)*deriv f r) := by
  unfold radialMassLaplacian
  rw [radialMassSlope_logarithmic n z hX r hr]
  ring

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

theorem radialScalarForm_symm (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (q f g : ℝ → ℝ) :
    radialScalarForm n z R q f g=radialScalarForm n z R q g f := by
  unfold radialScalarForm
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro r _ <;> ring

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

theorem radialSkewPair_cancellation (M A B C D x y u v : ℝ)
    (h1 : A+M*u=0) (h2 : B+M*v=0) (h3 : C-M*x=0) (h4 : D-M*y=0) :
    (x*A+y*B)+(u*C+v*D)=0 := by
  linear_combination x*h1+y*h2+u*h3+v*h4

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

theorem radialDrift_integral_lower (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hw : ∀ r ∈ Icc 0 R, 0 ≤ deriv (radialMatchedVelocity n z) r) :
    -((6-2*radialShootingA n)/2)*(∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2) ≤
      ∫ r in (0 : ℝ)..R, radialDriftDensity n z r*(deriv f r)^2 := by
  have hG := ((radialMassDensity_continuous n z hX hz).mul
    (hf.continuous_deriv_one.pow 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 R
  have hD := ((radialDriftDensity_continuousOn n z hX hz R).mul
    (hf.continuous_deriv_one.pow 2).continuousOn).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hR
  have hpoint : ∀ r ∈ Icc 0 R,
      -((6-2*radialShootingA n)/2)*(radialMassDensity n z r*(deriv f r)^2) ≤
        radialDriftDensity n z r*(deriv f r)^2 := by
    intro r hr
    rw [radialDriftDensity_eq n z hX hz r hr.1]
    have hM : 0 ≤ radialMassDensity n z r := by
      have hr0 := hr.1
      unfold radialMassDensity
      positivity
    nlinarith [mul_nonneg (mul_nonneg hM (hw r hr)) (sq_nonneg (deriv f r))]
  have hh := intervalIntegral.integral_mono_on hR
    (hG.const_mul (-((6-2*radialShootingA n)/2))) hD hpoint
  simpa only [intervalIntegral.integral_const_mul,Pi.mul_apply,Pi.pow_apply] using hh

theorem radialScalarForm_coercive (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R σ : ℝ) (hR : 0 ≤ R) (hσ : 4 ≤ σ)
    (q dq f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hq : ∀ r ∈ Icc 0 R, 0 ≤ q r)
    (hw : ∀ r ∈ Icc 0 R, 0 ≤ deriv (radialMatchedVelocity n z) r)
    (hsmall : 2*(∫ r in (0 : ℝ)..R, radialMassFlux n z r*dq r*(f r)^2) ≤
      radialScalarForm n z R q f f) :
    (3/4 : ℝ)*radialScalarForm n z R q f f ≤
      σ*radialScalarForm n z R q f f+radialScalarVirial n z R q dq f := by
  have hD := radialDrift_integral_lower n z hX hz R hR f hf hw
  have hE := radialScalarForm_nonneg n z R hR q f hq
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have hcoef : 1 ≤ σ-(6-2*radialShootingA n)/2 := by linarith
  have hbound := mul_le_mul_of_nonneg_right hcoef hE
  rw [radialScalarForm_diag] at hbound hsmall hE ⊢
  unfold radialScalarVirial
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The velocity of each actual matched profile has linear growth at infinity. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedVelocity_div_tendsto (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    Tendsto (fun r : ℝ => radialMatchedVelocity n z r/r) atTop (nhds (1/2 : ℝ)) := by
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold) (radialShootingM z)
    (Real.log innerBoundaryRadius)
  have hZ : Tendsto Z atTop (nhds (radialShootingM z,0)) :=
    (radialExteriorCanonical_spec hX).2.1.tendsto
  have hξ : Tendsto (fun r : ℝ => (Z (Real.log r)).2/(Z (Real.log r)).1)
      atTop (nhds (0 : ℂ)) := by
    simpa only [zero_div,Function.comp_def,Pi.div_apply] using
      (hZ.snd_nhds.div hZ.fst_nhds (radialShootingM_ne_zero z)).comp Real.tendsto_log_atTop
  have hscale : Tendsto (fun r : ℝ => 2/r^2) atTop (nhds (0 : ℝ)) := by
    have hh := (tendsto_inv_atTop_zero.pow 2).const_mul (2 : ℝ)
    simpa only [zero_pow (by decide : 2≠0),mul_zero,inv_pow,div_eq_mul_inv] using hh
  have hi := (Complex.continuous_im.tendsto (0 : ℂ)).comp hξ
  have ht := (tendsto_const_nhds (x := (1/2 : ℝ))).add
    (hscale.mul ((tendsto_const_nhds (x := ν.im)).add hi))
  simp only [Complex.zero_im,add_zero,zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop innerBoundaryRadius] with r hr
  exact (radialMatchedVelocity_logarithmic n z hX hz r hr).symm

theorem radialMatchedVelocity_eventually_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ∀ᶠ r : ℝ in atTop, |radialMatchedVelocity n z r| ≤ r := by
  have ht := (radialMatchedVelocity_div_tendsto n z hX hz).norm.eventually
    (gt_mem_nhds (by norm_num : ‖(1/2 : ℝ)‖ < 1))
  filter_upwards [ht,eventually_gt_atTop (0 : ℝ)] with r hr hr0
  rw [norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr0] at hr
  exact ((div_lt_one hr0).mp hr).le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoefficientTail
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial bounds for every actual coefficient in the outgoing energy trace. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_coefficient_tail :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ᶠ r : ℝ in atTop,
      0 ≤ radialMassDensity n z r ∧ radialMassDensity n z r ≤ 144*r^11 ∧
      |radialMassFlux n z r| ≤ 144*r^12 ∧
      0 ≤ radialSpectralPressure n z r ∧ radialSpectralPressure n z r ≤ 1/radialShootingA n ∧
      0 ≤ radialHardyFlux (radialShootingA n) r ∧ radialHardyFlux (radialShootingA n) r ≤ r^10 := by
  obtain ⟨d,hd,hW⟩ := radialMatched_uniform_weight_comparison
  filter_upwards [hW,radialMatched_global_pressure_bound] with n hwn hpn z hX hz
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  filter_upwards [radialMatchedVelocity_eventually_bound n z hX hz,
    eventually_gt_atTop (0 : ℝ)] with r hwr hr
  have hρ : radialHardyWeight (radialShootingA n) r ≤ 1 := by
    unfold radialHardyWeight
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by linarith)
  have hμ : ‖radialMatchedProfile n z r‖^2 ≤ 144 := by
    have hh := (hwn z r hr.le).2
    change ‖radialMatchedProfile n z r‖^2 ≤ 144*radialHardyWeight (radialShootingA n) r at hh
    linarith
  have hM0 : 0 ≤ radialMassDensity n z r := by
    unfold radialMassDensity
    positivity
  have hM : radialMassDensity n z r ≤ 144*r^11 := by
    unfold radialMassDensity
    nlinarith [mul_le_mul_of_nonneg_left hμ (pow_nonneg hr.le 11)]
  have hF : |radialMassFlux n z r| ≤ 144*r^12 := by
    change |radialMassDensity n z r*radialMatchedVelocity n z r| ≤ _
    rw [abs_mul,abs_of_nonneg hM0]
    calc
      _ ≤ radialMassDensity n z r*r := mul_le_mul_of_nonneg_left hwr hM0
      _ ≤ (144*r^11)*r := mul_le_mul_of_nonneg_right hM hr.le
      _ = _ := by ring
  have hP0 : 0 ≤ radialSpectralPressure n z r := by
    unfold radialSpectralPressure
    positivity
  have hP : radialSpectralPressure n z r ≤ 1/radialShootingA n := by
    exact (div_le_div_iff_of_pos_right ha).mpr (hpn z r hr.le)
  have hH0 : 0 ≤ radialHardyFlux (radialShootingA n) r := by
    unfold radialHardyFlux
    exact mul_nonneg (pow_nonneg hr.le 10) (radialHardyWeight_pos _ _).le
  have hH : radialHardyFlux (radialShootingA n) r ≤ r^10 := by
    simpa only [radialHardyFlux,mul_one] using mul_le_mul_of_nonneg_left hρ (pow_nonneg hr.le 10)
  exact ⟨hM0,hM,hF,hP0,hP,hH0,hH⟩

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

theorem radialSpectralBoundary_tendsto (n : ℕ) (z : ProfileMatchingBall)
    (s t : ℝ) (q f g : ℝ → ℝ)
    (hM : radialMassDensity n z =O[atTop] (fun r : ℝ => r^(11 : ℝ)))
    (hF : radialMassFlux n z =O[atTop] (fun r : ℝ => r^(12 : ℝ)))
    (hq : q =O[atTop] (fun r : ℝ => r^(0 : ℝ)))
    (hf : HasRadialEnergyDecay f) (hg : HasRadialEnergyDecay g) :
    Tendsto (fun R => radialSpectralBoundary n z R s t q f g) atTop (nhds 0) := by
  have hff := IsBigO.mul_atTop_rpow_of_isBigO_rpow (-8) (-8) (-16) hf.1 hf.1 (by norm_num)
  have hdd := IsBigO.mul_atTop_rpow_of_isBigO_rpow (-9) (-9) (-18) hf.2 hf.2 (by norm_num)
  have hFq := IsBigO.mul_atTop_rpow_of_isBigO_rpow 12 0 12 hF hq (by norm_num)
  have hP := IsBigO.mul_atTop_rpow_of_isBigO_rpow 12 (-16) (-4) hFq hff (by norm_num)
  have hG := IsBigO.mul_atTop_rpow_of_isBigO_rpow 12 (-18) (-4) hF hdd (by norm_num)
  have hT := (hf.1.const_mul_left s).add (hg.1.const_mul_left t)
  have hMT := IsBigO.mul_atTop_rpow_of_isBigO_rpow 11 (-8) 3 hM hT (by norm_num)
  have hD := IsBigO.mul_atTop_rpow_of_isBigO_rpow 3 (-9) (-4) hMT hf.2 (by norm_num)
  have hr := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<4)
  have hz := (((hP.trans_tendsto hr).sub (hG.trans_tendsto hr)).const_mul (1/2 : ℝ)).sub
    (hD.trans_tendsto hr)
  simp only [sub_self,mul_zero] at hz
  apply hz.congr'
  filter_upwards [] with r
  simp only [Pi.mul_apply,radialSpectralBoundary]
  ring

theorem radialHardyBoundary_tendsto (a : ℝ) (f : ℝ → ℝ)
    (hH : radialHardyFlux a =O[atTop] (fun r : ℝ => r^(10 : ℝ)))
    (hf : HasRadialEnergyDecay f) :
    Tendsto (fun R => radialHardyFlux a R*(f R)^2) atTop (nhds 0) := by
  have hff := IsBigO.mul_atTop_rpow_of_isBigO_rpow (-8) (-8) (-16) hf.1 hf.1 (by norm_num)
  have hP := IsBigO.mul_atTop_rpow_of_isBigO_rpow 10 (-16) (-4) hH hff (by norm_num)
  have hh := hP.trans_tendsto
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<4))
  change Tendsto (fun R => radialHardyFlux a R*(f R*f R)) atTop (nhds 0) at hh
  simpa only [pow_two] using hh

theorem radialMatched_weight_bigO :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 →
      radialMassDensity n z =O[atTop] (fun r : ℝ => r^(11 : ℝ)) ∧
      radialMassFlux n z =O[atTop] (fun r : ℝ => r^(12 : ℝ)) ∧
      radialSpectralPressure n z =O[atTop] (fun r : ℝ => r^(0 : ℝ)) ∧
      radialHardyFlux (radialShootingA n) =O[atTop] (fun r : ℝ => r^(10 : ℝ)) := by
  filter_upwards [radialMatched_coefficient_tail] with n hn z hX hz
  have hc := hn z hX hz
  refine ⟨IsBigO.of_bound 144 ?_,IsBigO.of_bound 144 ?_,
    IsBigO.of_bound (1/radialShootingA n) ?_,IsBigO.of_bound 1 ?_⟩
  · filter_upwards [hc,eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg hr.1,
      abs_of_nonneg (pow_nonneg hr0.le 11)] using hr.2.1
  · filter_upwards [hc,eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.rpow_ofNat,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr0.le 12)] using hr.2.2.1
  · filter_upwards [hc] with r hr
    simpa only [Real.rpow_zero,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg hr.2.2.2.1]
      using hr.2.2.2.2.1
  · filter_upwards [hc,eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg hr.2.2.2.2.2.1,
      abs_of_nonneg (pow_nonneg hr0.le 10),one_mul] using hr.2.2.2.2.2.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralQuotientJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact exterior jet after dividing an outgoing column by the background profile. -/

namespace DefocusingNLS

theorem spectralQuotientJet_hasDerivAt (ν : ℂ) (Y Q : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r) (hq0 : (Q (Real.log r)).1 ≠ 0)
    (hY : HasDerivAt (fun t => (Y t).1) (Y (Real.log r)).2 (Real.log r))
    (hQ : HasDerivAt (fun t => (Q t).1) (Q (Real.log r)).2 (Real.log r)) :
    HasDerivAt (fun s => (spectralQuotientJet ν Y Q s).1)
      (spectralQuotientJet ν Y Q r).2 r := by
  let A := Complex.exp (ν*(Real.log r : ℂ))
  let y := Y (Real.log r)
  let q := Q (Real.log r)
  have hlog := Real.hasDerivAt_log hr.ne'
  have hA := (hlog.ofReal_comp.const_mul ν).cexp
  have hy : HasDerivAt (fun s => (Y (Real.log s)).1) (y.2/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm]
      using hY.scomp r hlog
  have hq : HasDerivAt (fun s => (Q (Real.log s)).1) (q.2/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm]
      using hQ.scomp r hlog
  have hd := hA.mul (hy.mul (hq.inv hq0))
  apply hd.congr_deriv
  change A*(ν*(r⁻¹ : ℝ))*(y.1*q.1⁻¹)+
    A*((y.2/(r : ℂ))*q.1⁻¹+y.1*(-(q.2/(r : ℂ))/q.1^2))=
      A/(r : ℂ)*((ν*y.1+y.2)*q.1⁻¹-y.1*q.2*(q.1⁻¹)^2)
  push_cast
  field_simp
  ring

theorem spectralQuotientJet_bounds (ν : ℂ) (Y Q : ℝ → ℂ × ℂ)
    (M K D r : ℝ) (hr : 0 < r)
    (hY : ‖Y (Real.log r)‖ ≤ M) (hQ : ‖((Q (Real.log r)).1)⁻¹‖ ≤ K)
    (hQ' : ‖(Q (Real.log r)).2‖ ≤ D) :
    ‖(spectralQuotientJet ν Y Q r).1‖ ≤ r^ν.re*(M*K) ∧
      ‖(spectralQuotientJet ν Y Q r).2‖ ≤
        r^(ν.re-1)*(((‖ν‖+1)*M)*K+M*D*K^2) := by
  have hnorm : ‖Complex.exp (ν*(Real.log r : ℂ))‖=r^ν.re := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos hr]
    congr 1
    simp [Complex.mul_re,mul_comm]
  have hy := (norm_fst_le (Y (Real.log r))).trans hY
  have hyd := (norm_snd_le (Y (Real.log r))).trans hY
  have hM : 0 ≤ M := (norm_nonneg _).trans hY
  have hK : 0 ≤ K := (norm_nonneg _).trans hQ
  have hD : 0 ≤ D := (norm_nonneg _).trans hQ'
  constructor
  · change ‖Complex.exp (ν*(Real.log r : ℂ))*
      ((Y (Real.log r)).1*((Q (Real.log r)).1)⁻¹)‖ ≤ _
    rw [norm_mul,norm_mul,hnorm]
    gcongr
  · change ‖Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)*
      ((ν*(Y (Real.log r)).1+(Y (Real.log r)).2)*((Q (Real.log r)).1)⁻¹-
       (Y (Real.log r)).1*(Q (Real.log r)).2*(((Q (Real.log r)).1)⁻¹)^2)‖ ≤ _
    rw [norm_mul,norm_div,hnorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      Real.rpow_sub hr,Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ‖(ν*(Y (Real.log r)).1+(Y (Real.log r)).2)*((Q (Real.log r)).1)⁻¹‖+
          ‖(Y (Real.log r)).1*(Q (Real.log r)).2*(((Q (Real.log r)).1)⁻¹)^2‖ := norm_sub_le _ _
      _ = ‖ν*(Y (Real.log r)).1+(Y (Real.log r)).2‖*‖((Q (Real.log r)).1)⁻¹‖+
          ‖(Y (Real.log r)).1‖*‖(Q (Real.log r)).2‖*‖((Q (Real.log r)).1)⁻¹‖^2 := by
        simp only [norm_mul,norm_pow]
      _ ≤ (‖ν‖*‖(Y (Real.log r)).1‖+‖(Y (Real.log r)).2‖)*
          ‖((Q (Real.log r)).1)⁻¹‖+
          ‖(Y (Real.log r)).1‖*‖(Q (Real.log r)).2‖*‖((Q (Real.log r)).1)⁻¹‖^2 := by
        gcongr
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ (‖ν‖*M+M)*K+M*D*K^2 := by gcongr
      _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousQuotientDecay
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Gauge decay from eventual normalized outgoing bounds -/

open Set Filter Topology Asymptotics

namespace DefocusingNLS

theorem homogeneousQuotient_energy_decay (ν : ℂ) (hν : ν.re ≤ -8)
    (Y Q : ℝ → ℂ × ℂ) (M K D : ℝ)
    (hY : ∀ᶠ t in atTop, ‖Y t‖ ≤ M)
    (hQ : ∀ᶠ t in atTop, ‖((Q t).1)⁻¹‖ ≤ K)
    (hQ' : ∀ᶠ t in atTop, ‖(Q t).2‖ ≤ D)
    (hQ0 : ∀ᶠ t in atTop, (Q t).1 ≠ 0)
    (hYd : ∀ᶠ t in atTop, HasDerivAt (fun s => (Y s).1) (Y t).2 t)
    (hQd : ∀ᶠ t in atTop, HasDerivAt (fun s => (Q s).1) (Q t).2 t) :
    let F := fun r => (spectralQuotientJet ν Y Q r).1
    F =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv F =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ)) ∧
      ∀ᶠ r in atTop, DifferentiableAt ℝ F r := by
  intro F
  have hb := Real.tendsto_log_atTop.eventually (hY.and (hQ.and hQ'))
  have hv : F =O[atTop] (fun r : ℝ => r ^ ν.re) := by
    apply IsBigO.of_bound (M * K)
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [F, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr0 _), mul_comm] using
      (spectralQuotientJet_bounds ν Y Q M K D r hr0 hr.1 hr.2.1 hr.2.2).1
  have hd : (fun r => (spectralQuotientJet ν Y Q r).2) =O[atTop]
      (fun r : ℝ => r ^ (ν.re - 1)) := by
    apply IsBigO.of_bound (((‖ν‖ + 1) * M) * K + M * D * K ^ 2)
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with r hr hr0
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr0 _), mul_comm] using
      (spectralQuotientJet_bounds ν Y Q M K D r hr0 hr.1 hr.2.1 hr.2.2).2
  have hp (a b : ℝ) (hab : a ≤ b) :
      (fun r : ℝ => r ^ a) =O[atTop] (fun r : ℝ => r ^ b) := by
    apply Eventually.isBigO
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _)]
    exact Real.rpow_le_rpow_of_exponent_le hr hab
  have hder : ∀ᶠ r in atTop, HasDerivAt F (spectralQuotientJet ν Y Q r).2 r := by
    filter_upwards [Real.tendsto_log_atTop.eventually (hQ0.and (hYd.and hQd)),
      eventually_gt_atTop (0 : ℝ)] with r hr hr0
    exact spectralQuotientJet_hasDerivAt ν Y Q r hr0 hr.1 hr.2.1 hr.2.2
  refine ⟨hv.trans (hp _ _ hν), ?_, hder.mono (fun _ h => h.differentiableAt)⟩
  apply (hd.trans (hp _ _ (by linarith : ν.re - 1 ≤ -9))).congr' _ EventuallyEq.rfl
  exact hder.mono (fun _ h => h.deriv.symm)

theorem homogeneousComplexEnergyDecay_real
    (F : ℝ → ℂ)
    (hF : F =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)))
    (hdF : deriv F =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ)))
    (hfd : ∀ᶠ r in atTop, DifferentiableAt ℝ F r)
    (L : ℂ →L[ℝ] ℝ) : HasRadialEnergyDecay (fun r => L (F r)) := by
  have hb (G : ℝ → ℂ) : (fun r => L (G r)) =O[atTop] G :=
    IsBigO.of_bound ‖L‖ (Eventually.of_forall (fun r => L.le_opNorm (G r)))
  refine ⟨(hb F).trans hF, ?_⟩
  apply ((hb (deriv F)).trans hdF).congr' _ EventuallyEq.rfl
  filter_upwards [hfd] with r hr
  exact (L.hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt).deriv.symm

theorem homogeneousQuotient_energy_decay_of_limits
    (ν : ℂ) (hν : ν.re ≤ -8) (Y Q : ℝ → ℂ × ℂ) (y₀ : ℂ × ℂ) (q₀ : ℂ)
    (hq₀ : q₀ ≠ 0) (hy : Tendsto Y atTop (𝓝 y₀))
    (hq : Tendsto Q atTop (𝓝 (q₀, 0)))
    (hYd : ∀ᶠ t in atTop, HasDerivAt (fun s => (Y s).1) (Y t).2 t)
    (hQd : ∀ᶠ t in atTop, HasDerivAt (fun s => (Q s).1) (Q t).2 t) :
    let F := fun r => (spectralQuotientJet ν Y Q r).1
    F =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv F =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ)) ∧
      ∀ᶠ r in atTop, DifferentiableAt ℝ F r := by
  have hqi := (hq.fst_nhds.inv₀ hq₀).norm
  have hyb := (hy.norm.eventually (gt_mem_nhds
    (show ‖y₀‖ < ‖y₀‖ + 1 by linarith))).mono (fun _ h => h.le)
  have hqib := (hqi.eventually (gt_mem_nhds
    (show ‖q₀⁻¹‖ < ‖q₀⁻¹‖ + 1 by linarith))).mono (fun _ h => h.le)
  have hqdb := (hq.snd_nhds.norm.eventually (gt_mem_nhds
    (show ‖(0 : ℂ)‖ < 1 by norm_num))).mono (fun _ h => h.le)
  have hqn := hq.fst_nhds.eventually (eventually_ne_nhds hq₀)
  exact homogeneousQuotient_energy_decay ν hν Y Q (‖y₀‖ + 1) (‖q₀⁻¹‖ + 1) 1
    hyb hqib hqdb hqn hYd hQd

theorem homogeneousQuotient_value (ν μ : ℂ) (Y Q : ℝ → ℂ × ℂ) (r : ℝ) :
    (spectralPhysicalJet (μ + ν) Y r).1 /
      (Complex.exp (μ * (Real.log r : ℂ)) * (Q (Real.log r)).1) =
        (spectralQuotientJet ν Y Q r).1 := by
  have he : Complex.exp ((μ + ν) * (Real.log r : ℂ)) =
      Complex.exp (μ * (Real.log r : ℂ)) * Complex.exp (ν * (Real.log r : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  change Complex.exp ((μ + ν) * (Real.log r : ℂ)) * (Y (Real.log r)).1 /
    (Complex.exp (μ * (Real.log r : ℂ)) * (Q (Real.log r)).1) = _
  rw [he]
  simp only [spectralQuotientJet, div_eq_mul_inv, mul_inv_rev]
  have hn := Complex.exp_ne_zero (μ * (Real.log r : ℂ))
  calc
    _ = (Complex.exp (μ * (Real.log r : ℂ)) *
        (Complex.exp (μ * (Real.log r : ℂ)))⁻¹) *
        (Complex.exp (ν * (Real.log r : ℂ)) * ((Y (Real.log r)).1 * (Q (Real.log r)).1⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

theorem homogeneousEventuallyEq_deriv_atTop {F G : ℝ → ℂ}
    (h : F =ᶠ[atTop] G) : deriv F =ᶠ[atTop] deriv G := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop T] with r hr
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact hT s hs.le

theorem homogeneousComplexEnergyDecay_congr {F G : ℝ → ℂ}
    (h : F =ᶠ[atTop] G)
    (hF : F =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)))
    (hdF : deriv F =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ))) :
    G =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv G =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ)) := by
  exact ⟨hF.congr' h EventuallyEq.rfl,
    hdF.congr' (homogeneousEventuallyEq_deriv_atTop h) EventuallyEq.rfl⟩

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMatchedQuotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual outgoing channels divided by the matched profile -/

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

namespace DefocusingNLS
open ProfileCertificate
local notation "V₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem canonical_position_derivatives
    (ν eta M : ℂ) (m : ℕ) (L : ℝ) (c : ℂ × ℂ)
    (Y : ℂ → ℝ → V₄) (hY : IsCanonicalHolomorphicColumn ν eta M m L c Y)
    (lam : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (Y lam s).1.1) (Y lam t).1.2 t ∧
      HasDerivAt (fun s => (Y lam s).2.1) (Y lam t).2.2 t := by
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t
    (hY.1 lam t ht)
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t
    (hY.1 lam t ht)
  have hp' := homogeneousPair_fst_hasDerivAt hp
  have hm' := homogeneousPair_fst_hasDerivAt hm
  constructor
  · simpa only [ContinuousLinearMap.coe_fst', Function.comp_def,
      circularLeadingField, circularBoundedField, Prod.fst_add, zero_add] using hp'
  · simpa only [ContinuousLinearMap.coe_snd', Function.comp_def,
      circularLeadingField, circularBoundedField, Prod.fst_add, Prod.snd_add, zero_add] using hm'

private theorem quotient_combination_value
    (ν μ : ℂ) (Y Z Q : ℝ → ℂ × ℂ) (a b : ℂ) (r : ℝ) :
    (a * (spectralPhysicalJet (μ + ν) Y r).1 +
      b * (spectralPhysicalJet (μ + ν) Z r).1) /
      (Complex.exp (μ * (Real.log r : ℂ)) * (Q (Real.log r)).1) =
    (spectralQuotientJet ν (fun t => a • Y t + b • Z t) Q r).1 := by
  rw [add_div, mul_div_assoc, mul_div_assoc,
    homogeneousQuotient_value, homogeneousQuotient_value]
  simp only [spectralQuotientJet, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

theorem homogeneous_matched_quotient_decay
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta lam : ℂ) (hlam : 4 ≤ lam.re)
    (F G : ℝ → ℂ) (Yp Ym : ℂ → ℝ → V₄)
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    (c : ℂ × ℂ) (R₀ : ℝ)
    (hstate : ∀ r, R₀ ≤ r → harmonicRadialState F G r =
      c.1 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Yp lam) r +
      c.2 • spectralPhysicalPair (radialShootingNu (n + radialInnerShootingThreshold) z - 2 * lam)
        (star (radialShootingNu (n + radialInnerShootingThreshold) z) - 2 * lam) (Ym lam) r) :
    let Q := radialMatchedEvenProfile n z
    ((fun r => F r / Q r) =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv (fun r => F r / Q r) =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ))) ∧
    ((fun r => G r / star (Q r)) =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv (fun r => G r / star (Q r)) =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ))) := by
  intro Q
  let ν := radialShootingNu (n + radialInnerShootingThreshold) z
  let W := radialExteriorCanonical ν (n + radialInnerShootingThreshold)
    (radialShootingM z) (Real.log innerBoundaryRadius)
  let Wm := fun t => (star (W t).1, star (W t).2)
  let P := fun t => c.1 • (Yp lam t).1 + c.2 • (Ym lam t).1
  let S := fun t => c.1 • (Yp lam t).2 + c.2 • (Ym lam t).2
  have hW := radialExteriorCanonical_spec hX
  have hM : radialShootingM z ≠ 0 := radialShootingM_ne_zero z
  have hWm : Tendsto Wm atTop (𝓝 (star (radialShootingM z), 0)) := by
    simpa only [Wm, W, ν, star_zero, Function.comp_def] using
      (continuous_star.continuousAt.tendsto.comp hW.2.1.tendsto.fst_nhds).prodMk_nhds
        (continuous_star.continuousAt.tendsto.comp hW.2.1.tendsto.snd_nhds)
  have hP : Tendsto P atTop (𝓝 (c.1, 0)) := by
    simpa only [P, Prod.fst, smul_zero, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, Prod.mk_add_mk] using
      ((hYp.2.1 lam).fst_nhds.const_smul c.1).add ((hYm.2.1 lam).fst_nhds.const_smul c.2)
  have hS : Tendsto S atTop (𝓝 (c.2, 0)) := by
    simpa only [S, Prod.snd, smul_zero, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, Prod.mk_add_mk] using
      ((hYp.2.1 lam).snd_nhds.const_smul c.1).add ((hYm.2.1 lam).snd_nhds.const_smul c.2)
  have hPd : ∀ᶠ t in atTop, HasDerivAt (fun s => (P s).1) (P t).2 t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change HasDerivAt (fun s => c.1 * (Yp lam s).1.1 + c.2 * (Ym lam s).1.1)
      (c.1 * (Yp lam t).1.2 + c.2 * (Ym lam t).1.2) t
    exact (((canonical_position_derivatives _ _ _ _ _ _ Yp hYp lam t ht).1).const_mul c.1).add
        (((canonical_position_derivatives _ _ _ _ _ _ Ym hYm lam t ht).1).const_mul c.2)
  have hSd : ∀ᶠ t in atTop, HasDerivAt (fun s => (S s).1) (S t).2 t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change HasDerivAt (fun s => c.1 * (Yp lam s).2.1 + c.2 * (Ym lam s).2.1)
      (c.1 * (Yp lam t).2.2 + c.2 * (Ym lam t).2.2) t
    exact (((canonical_position_derivatives _ _ _ _ _ _ Yp hYp lam t ht).2).const_mul c.1).add
        (((canonical_position_derivatives _ _ _ _ _ _ Ym hYm lam t ht).2).const_mul c.2)
  have hWd : ∀ᶠ t in atTop, HasDerivAt (fun s => (W s).1) (W t).2 t := by
    filter_upwards [eventually_ge_atTop (Real.log innerBoundaryRadius)] with t ht
    exact homogeneousPair_fst_hasDerivAt ((hW.2.2 t ht).2)
  have hWmd : ∀ᶠ t in atTop, HasDerivAt (fun s => (Wm s).1) (Wm t).2 t := by
    filter_upwards [hWd] with t ht
    exact ht.star
  have hν : (-2 * lam).re ≤ -8 := by
    norm_num [Complex.mul_re]
    linarith
  have hplus := homogeneousQuotient_energy_decay_of_limits (-2 * lam) hν P W
    (c.1, 0) (radialShootingM z) hM hP hW.2.1.tendsto hPd hWd
  have hminus := homogeneousQuotient_energy_decay_of_limits (-2 * lam) hν S Wm
    (c.2, 0) (star (radialShootingM z)) (star_ne_zero.mpr hM) hS hWm hSd hWmd
  have hQ (r : ℝ) (hr : innerBoundaryRadius < r) :
      Q r = Complex.exp (ν * (Real.log r : ℂ)) * (W (Real.log r)).1 := by
    dsimp only [Q]
    rw [radialMatchedEvenProfile_nonneg n z r (by linarith [innerBoundaryRadius_bounds.1])]
    simp only [radialMatchedProfile, ite_eq_right hr.not_ge,
      radialShootingExteriorProfile, radialPhysicalExterior, W, ν]
  have hQm (r : ℝ) (hr : innerBoundaryRadius < r) :
      star (Q r) = Complex.exp (star ν * (Real.log r : ℂ)) * (Wm (Real.log r)).1 := by
    rw [hQ r hr]
    simp only [star_mul, Wm, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    ring
  have hep : (fun r => (spectralQuotientJet (-2 * lam) P W r).1) =ᶠ[atTop]
      (fun r => F r / Q r) := by
    filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop innerBoundaryRadius] with r hr hri
    have hs := congrArg (fun v : V₄ => v.1.1) (hstate r hr)
    change F r = _ at hs
    rw [hs, hQ r hri]
    simpa only [P, ν, spectralPhysicalPair, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      sub_eq_add_neg, neg_mul] using
      (quotient_combination_value (-2 * lam) ν (fun t => (Yp lam t).1)
        (fun t => (Ym lam t).1) W c.1 c.2 r).symm
  have hem : (fun r => (spectralQuotientJet (-2 * lam) S Wm r).1) =ᶠ[atTop]
      (fun r => G r / star (Q r)) := by
    filter_upwards [eventually_ge_atTop R₀, eventually_gt_atTop innerBoundaryRadius] with r hr hri
    have hs := congrArg (fun v : V₄ => v.2.1) (hstate r hr)
    change G r = _ at hs
    rw [hs, hQm r hri]
    simpa only [S, ν, spectralPhysicalPair, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, sub_eq_add_neg, neg_mul] using
      (quotient_combination_value (-2 * lam) (star ν) (fun t => (Yp lam t).2)
        (fun t => (Ym lam t).2) Wm c.1 c.2 r).symm
  exact ⟨homogeneousComplexEnergyDecay_congr hep hplus.1 hplus.2.1,
    homogeneousComplexEnergyDecay_congr hem hminus.1 hminus.2.1⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGaugeDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Energy decay of the actual logarithmic gauge channels -/

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem homogeneousGauge_energy_decay
    (Q F G f g : ℝ → ℂ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hQ : ∀ r, Q r ≠ 0)
    (hpair : ∀ r, (Q r * (f r + Complex.I * g r),
      star (Q r) * (f r - Complex.I * g r)) = (F r, G r))
    (hU : (fun r => F r / Q r) =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)))
    (hdU : deriv (fun r => F r / Q r) =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ)))
    (hV : (fun r => G r / star (Q r)) =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)))
    (hdV : deriv (fun r => G r / star (Q r)) =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ))) :
    (f =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv f =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ))) ∧
    (g =O[atTop] (fun r : ℝ => r ^ (-8 : ℝ)) ∧
      deriv g =O[atTop] (fun r : ℝ => r ^ (-9 : ℝ))) := by
  let U := fun r => F r / Q r
  let V := fun r => G r / star (Q r)
  have hUE : U = fun r => f r + Complex.I * g r := by
    funext r
    dsimp only [U]
    have hp : Q r * (f r + Complex.I * g r) = F r := congrArg Prod.fst (hpair r)
    rw [← hp]
    apply (div_eq_iff (hQ r)).2
    ring
  have hVE : V = fun r => f r - Complex.I * g r := by
    funext r
    dsimp only [V]
    have hp : star (Q r) * (f r - Complex.I * g r) = G r := congrArg Prod.snd (hpair r)
    rw [← hp]
    apply (div_eq_iff (star_ne_zero.mpr (hQ r))).2
    ring
  have hUd : deriv U = fun r => deriv f r + Complex.I * deriv g r := by
    rw [hUE]
    funext r
    exact ((hf r).hasDerivAt.add ((hg r).hasDerivAt.const_mul Complex.I)).deriv
  have hVd : deriv V = fun r => deriv f r - Complex.I * deriv g r := by
    rw [hVE]
    funext r
    exact ((hf r).hasDerivAt.sub ((hg r).hasDerivAt.const_mul Complex.I)).deriv
  have hfe : f = fun r => (1 / 2 : ℂ) * (U r + V r) := by
    rw [hUE, hVE]
    funext r
    ring
  have hge : g = fun r => (1 / (2 * Complex.I) : ℂ) * (U r - V r) := by
    rw [hUE, hVE]
    funext r
    field_simp [Complex.I_ne_zero] <;> ring
  have hdfe : deriv f = fun r => (1 / 2 : ℂ) * (deriv U r + deriv V r) := by
    rw [hUd, hVd]
    funext r
    ring
  have hdge : deriv g = fun r => (1 / (2 * Complex.I) : ℂ) * (deriv U r - deriv V r) := by
    rw [hUd, hVd]
    funext r
    field_simp [Complex.I_ne_zero] <;> ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hfe]
    exact (hU.add hV).const_mul_left _
  · rw [hdfe]
    exact (hdU.add hdV).const_mul_left _
  · rw [hge]
    exact (hU.sub hV).const_mul_left _
  · rw [hdge]
    exact (hdU.sub hdV).const_mul_left _

theorem homogeneous_matched_gauge_decay
    (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℂ) (N : ℕ) (hN : 7 ≤ N)
    (lam : ℂ) (hlam : 4 ≤ lam.re)
    (F G : ℝ → ℂ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (he : IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) eta lam F G)
    (hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(F r, G r)‖ ≤ M)
    (hL2F : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N F r‖ ^ 2) (Ioi 0))
    (hL2G : IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N G r‖ ^ 2) (Ioi 0))
    (Yp Ym : ℂ → ℝ → (ℂ × ℂ) × (ℂ × ℂ))
    (hYp : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (1, 0) Yp)
    (hYm : IsCanonicalHolomorphicColumn (radialShootingNu (n + radialInnerShootingThreshold) z)
      eta (radialShootingM z) (n + radialInnerShootingThreshold)
      (Real.log innerBoundaryRadius) (0, 1) Ym)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hpair : ∀ r, (radialMatchedEvenProfile n z r * (f r + Complex.I * g r),
      star (radialMatchedEvenProfile n z r) * (f r - Complex.I * g r)) = (F r, G r)) :
    (∀ L : ℂ →L[ℝ] ℝ, HasRadialEnergyDecay (fun r => L (f r))) ∧
      (∀ L : ℂ →L[ℝ] ℝ, HasRadialEnergyDecay (fun r => L (g r))) := by
  obtain ⟨c, R₀, _, hstate⟩ := homogeneous_matched_pair_canonical_tail n z hX hz eta N hN
    lam (by linarith) F G hF hG he hbounded hL2F hL2G Yp Ym hYp hYm
  obtain ⟨hU, hV⟩ := homogeneous_matched_quotient_decay n z hX eta lam hlam
    F G Yp Ym hYp hYm c R₀ hstate
  obtain ⟨hfd, hgd⟩ := homogeneousGauge_energy_decay (radialMatchedEvenProfile n z) F G f g
    (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))
    (radialMatchedEvenProfile_ne_zero n z hX) hpair hU.1 hU.2 hV.1 hV.2
  exact ⟨fun L => homogeneousComplexEnergyDecay_real f hfd.1 hfd.2
      (Eventually.of_forall (hf.differentiable (by norm_num))) L,
    fun L => homogeneousComplexEnergyDecay_real g hgd.1 hgd.2
      (Eventually.of_forall (hg.differentiable (by norm_num))) L⟩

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

theorem radialAngularForm_symm (n : ℕ) (z : ProfileMatchingBall) (R : ℝ) (f g : ℝ → ℝ) :
    radialAngularForm n z R f g=radialAngularForm n z R g f := by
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

theorem radialAngularScalarForm_symm (n : ℕ) (z : ProfileMatchingBall) (η R : ℝ)
    (q f g : ℝ → ℝ) :
    radialAngularScalarForm n z η R q f g=radialAngularScalarForm n z η R q g f := by
  unfold radialAngularScalarForm
  rw [radialScalarForm_symm n z R q f g,radialAngularForm_symm n z R f g]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularComplexEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact energy identity in each spherical-harmonic channel.

Four real functions encode the real and imaginary parts of the two independent
components. The imaginary spectral parameter cancels by Green symmetry.
-/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialAngularComplexSpectral_energy_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η R σ τ : ℝ) (hR : 0 ≤ R)
    (q dq p dp : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 R))
    (hdq : ContinuousOn dq (Icc 0 R)) (hp : ContinuousOn p (Icc 0 R))
    (hdp : ContinuousOn dp (Icc 0 R))
    (hq' : ∀ r ∈ Ioo 0 R, HasDerivAt q (dq r) r)
    (hp' : ∀ r ∈ Ioo 0 R, HasDerivAt p (dp r) r)
    (f : Fin 4 → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hsys : ∀ r ∈ Icc 0 R,
      radialAngularScalarAction n z η q (f 0) r+radialMassDensity n z r*
        radialSpectralTest n z σ (-τ) (f 2) (f 3) r=0 ∧
      radialAngularScalarAction n z η q (f 1) r+radialMassDensity n z r*
        radialSpectralTest n z σ τ (f 3) (f 2) r=0 ∧
      radialAngularScalarAction n z η p (f 2) r-radialMassDensity n z r*
        radialSpectralTest n z σ (-τ) (f 0) (f 1) r=0 ∧
      radialAngularScalarAction n z η p (f 3) r-radialMassDensity n z r*
        radialSpectralTest n z σ τ (f 1) (f 0) r=0) :
    (σ*radialAngularScalarForm n z η R q (f 0) (f 0)+radialAngularScalarVirial n z η R q dq (f 0)+
      radialAngularScalarBoundary n z η R σ (-τ) q (f 0) (f 1))+
    (σ*radialAngularScalarForm n z η R q (f 1) (f 1)+radialAngularScalarVirial n z η R q dq (f 1)+
      radialAngularScalarBoundary n z η R σ τ q (f 1) (f 0))+
    (σ*radialAngularScalarForm n z η R p (f 2) (f 2)+radialAngularScalarVirial n z η R p dp (f 2)+
      radialAngularScalarBoundary n z η R σ (-τ) p (f 2) (f 3))+
    (σ*radialAngularScalarForm n z η R p (f 3) (f 3)+radialAngularScalarVirial n z η R p dp (f 3)+
      radialAngularScalarBoundary n z η R σ τ p (f 3) (f 2))=0 := by
  let T0 := radialSpectralTest n z σ (-τ) (f 0) (f 1)
  let T1 := radialSpectralTest n z σ τ (f 1) (f 0)
  let T2 := radialSpectralTest n z σ (-τ) (f 2) (f 3)
  let T3 := radialSpectralTest n z σ τ (f 3) (f 2)
  let A0 := radialAngularScalarAction n z η q (f 0)
  let A1 := radialAngularScalarAction n z η q (f 1)
  let A2 := radialAngularScalarAction n z η p (f 2)
  let A3 := radialAngularScalarAction n z η p (f 3)
  have hTi (i j : Fin 4) (s t : ℝ) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 R)) :
      IntervalIntegrable (fun r => radialSpectralTest n z s t (f i) (f j) r*
        radialAngularScalarAction n z η u (f i) r) MeasureTheory.volume 0 R :=
    ((radialSpectralTest_continuousOn n z hX hz R s t (f i) (f j) (hf i)
      ((hf j).of_le (by norm_num))).mul
      (radialAngularScalarAction_continuousOn n z hX hz η R u (f i) hu (hf i))).intervalIntegrable_of_Icc hR
  have h0 := hTi 0 1 σ (-τ) q hq
  have h1 := hTi 1 0 σ τ q hq
  have h2 := hTi 2 3 σ (-τ) p hp
  have h3 := hTi 3 2 σ τ p hp
  have he : (∫ r in (0 : ℝ)..R,
      (T0 r*A0 r+T1 r*A1 r)+(T2 r*A2 r+T3 r*A3 r))=0 := by
    calc
      _ = ∫ _r in (0 : ℝ)..R, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR] at hr
        obtain ⟨hA,hB,hC,hD⟩ := hsys r hr
        exact radialSkewPair_cancellation _ _ _ _ _ _ _ _ _ hA hB hC hD
      _ = 0 := by simp
  rw [intervalIntegral.integral_add (h0.add h1) (h2.add h3),
    intervalIntegral.integral_add h0 h1,intervalIntegral.integral_add h2 h3] at he
  rw [radialAngularScalarForm_spectralTest_boundary n z hX hz η R σ (-τ) hR q dq (f 0) (f 1)
      hq hdq hq' (hf 0) ((hf 1).of_le (by norm_num)),
    radialAngularScalarForm_spectralTest_boundary n z hX hz η R σ τ hR q dq (f 1) (f 0)
      hq hdq hq' (hf 1) ((hf 0).of_le (by norm_num)),
    radialAngularScalarForm_spectralTest_boundary n z hX hz η R σ (-τ) hR p dp (f 2) (f 3)
      hp hdp hp' (hf 2) ((hf 3).of_le (by norm_num)),
    radialAngularScalarForm_spectralTest_boundary n z hX hz η R σ τ hR p dp (f 3) (f 2)
      hp hdp hp' (hf 3) ((hf 2).of_le (by norm_num)),
    radialAngularScalarForm_symm n z η R q (f 1) (f 0),
    radialAngularScalarForm_symm n z η R p (f 3) (f 2)] at he
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive angular energy, radial monotonicity, and vanishing outgoing angular trace. -/

open Set Filter Asymptotics
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialAngularForm_mono (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (f : ℝ → ℝ) (hf : Continuous f) :
    MonotoneOn (fun R => radialAngularForm n z R f f) (Ici 0) := by
  have hK := (radialAngularDensity_continuous n z hX hz).mul (hf.pow 2)
  intro R hR S _hS hRS
  have hpos : 0 ≤ ∫ r in R..S, radialAngularDensity n z r*(f r)^2 := by
    apply intervalIntegral.integral_nonneg hRS
    intro r hr
    have hr0 := hR.trans hr.1
    unfold radialAngularDensity
    positivity
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hK.intervalIntegrable (μ := MeasureTheory.volume) 0 R)
    (hK.intervalIntegrable (μ := MeasureTheory.volume) R S)
  simp only [Pi.mul_apply,Pi.pow_apply] at he
  change radialAngularForm n z R f f ≤ radialAngularForm n z S f f
  rw [radialAngularForm_diag,radialAngularForm_diag]
  linarith

theorem radialAngularForm_coercive (n : ℕ) (z : ProfileMatchingBall)
    (R σ : ℝ) (hR : 0 ≤ R) (hσ : 4 ≤ σ) (f : ℝ → ℝ)
    (hv : ∀ r ∈ Icc 0 R, 0 ≤ radialMatchedVelocityRatio n z r) :
    (3/4 : ℝ)*radialAngularForm n z R f f ≤
      σ*radialAngularForm n z R f f+radialAngularVirial n z R f := by
  have hA := radialAngularForm_nonneg n z R hR f
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have hV : 0 ≤ ∫ r in (0 : ℝ)..R,
      radialMatchedVelocityRatio n z r*radialAngularDensity n z r*(f r)^2 := by
    apply intervalIntegral.integral_nonneg hR
    intro r hr
    have hr0 := hr.1
    have hvr := hv r hr
    unfold radialAngularDensity
    positivity
  have hcoef : 1 ≤ σ-(6-2*radialShootingA n)/2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hA
  unfold radialAngularVirial
  nlinarith

theorem radialMatched_angular_density_bigO :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      radialAngularDensity n z =O[atTop] (fun r : ℝ => r^(9 : ℝ)) := by
  obtain ⟨d,_hd,hW⟩ := radialMatched_uniform_weight_comparison
  filter_upwards [hW] with n hn z
  refine IsBigO.of_bound 144 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hμ := (hn z r hr.le).2
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have hρ : radialHardyWeight (radialShootingA n) r ≤ 1 := by
    unfold radialHardyWeight
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by linarith)
  have hp : ‖radialMatchedProfile n z r‖^2 ≤ 144 := by
    change ‖radialMatchedProfile n z r‖^2 ≤ 144*radialHardyWeight (radialShootingA n) r at hμ
    linarith
  have hK : 0 ≤ radialAngularDensity n z r := by
    unfold radialAngularDensity
    positivity
  simp only [Real.norm_eq_abs,Real.rpow_ofNat,abs_of_nonneg hK,
    abs_of_nonneg (pow_nonneg hr.le 9)]
  unfold radialAngularDensity
  nlinarith [mul_le_mul_of_nonneg_left hp (pow_nonneg hr.le 9)]

theorem radialAngularBoundary_tendsto (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (f : ℝ → ℝ) (hf : HasRadialEnergyDecay f)
    (hK : radialAngularDensity n z =O[atTop] (fun r : ℝ => r^(9 : ℝ))) :
    Tendsto (fun R => radialAngularBoundary n z R f) atTop (nhds 0) := by
  have hw : radialMatchedVelocity n z =O[atTop] (fun r : ℝ => r^(1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [radialMatchedVelocity_eventually_bound n z hX hz,
      eventually_gt_atTop (0 : ℝ)] with r hwr hr
    simpa only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos hr,one_mul] using hwr
  have hKw := IsBigO.mul_atTop_rpow_of_isBigO_rpow 9 1 10 hK hw (by norm_num)
  have hff := IsBigO.mul_atTop_rpow_of_isBigO_rpow (-8) (-8) (-16) hf.1 hf.1 (by norm_num)
  have hT := IsBigO.mul_atTop_rpow_of_isBigO_rpow 10 (-16) (-4) hKw hff (by norm_num)
  have ht := (hT.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<4))).const_mul
    (1/2 : ℝ)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [] with R
  simp only [Pi.mul_apply,radialAngularBoundary]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialEnergyZero
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing weighted energy forces a radial function with zero boundary trace to vanish. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialGradientEnergy_zero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (_hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hfR : f R=0)
    (hE : (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2)=0) :
    ∀ r ∈ Icc 0 R, f r=0 := by
  let G := fun r => radialMassDensity n z r*(deriv f r)^2
  have hGc : Continuous G := (radialMassDensity_continuous n z hX hz).mul
    (hf.continuous_deriv_one.pow 2)
  have hGn : ∀ r ∈ Icc 0 R, 0 ≤ G r := by
    intro r hr
    have hr0 := hr.1
    dsimp [G,radialMassDensity]
    positivity
  have hdf : ∀ r ∈ Ioo 0 R, deriv f r=0 := by
    intro r hr
    by_contra hn
    have hGp : 0 < G r := by
      have hq : 0 < ‖radialMatchedProfile n z r‖ :=
        norm_pos_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.1.le)
      dsimp [G,radialMassDensity]
      exact mul_pos (mul_pos (pow_pos hr.1 11) (sq_pos_of_pos hq)) (sq_pos_of_ne_zero hn)
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (lt_trans hr.1 hr.2) (show ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 R) from continuousOn_const)
      hGc.continuousOn (fun x hx => hGn x ⟨hx.1.le,hx.2⟩) ⟨r,⟨hr.1.le,hr.2.le⟩,hGp⟩
    simp only [intervalIntegral.integral_zero] at hi
    change 0 < ∫ r in (0 : ℝ)..R, G r at hi
    exact (ne_of_gt hi) hE
  intro r hr
  rcases hr.2.eq_or_lt with he | hlt
  · simpa only [he] using hfR
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn
      (hf.differentiable (by norm_num)).differentiableOn
    have hc0 : 0 < c := lt_of_le_of_lt hr.1 hc.1
    rw [hdf c ⟨hc0,hc.2⟩,hfR] at he
    have hn : R-r≠0 := (sub_pos.mpr hlt).ne'
    have hz' := (div_eq_zero_iff).mp he.symm
    rcases hz' with hz' | hz'
    · linarith
    · exact (hn hz').elim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialEnergyMonotone
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positivity and monotonicity turn vanishing outer traces into zero energy. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialScalarForm_mono (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (q f : ℝ → ℝ) (hq : Continuous q)
    (hqn : ∀ r, 0 ≤ r → 0 ≤ q r) (hf : ContDiff ℝ 1 f) :
    MonotoneOn (fun R => radialScalarForm n z R q f f) (Ici 0) := by
  have hG := (radialMassDensity_continuous n z hX hz).mul
    (hf.continuous_deriv_one.pow 2)
  have hP := ((radialMassDensity_continuous n z hX hz).mul hq).mul (hf.continuous.pow 2)
  intro R hR S _hS hRS
  have hGn : 0 ≤ ∫ r in R..S, radialMassDensity n z r*(deriv f r)^2 := by
    apply intervalIntegral.integral_nonneg hRS
    intro r hr
    have hr0 := hR.trans hr.1
    unfold radialMassDensity
    positivity
  have hPn : 0 ≤ ∫ r in R..S, radialMassDensity n z r*q r*(f r)^2 := by
    apply intervalIntegral.integral_nonneg hRS
    intro r hr
    have hr0 := hR.trans hr.1
    have hqr := hqn r hr0
    unfold radialMassDensity
    positivity
  have hGa := intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (μ := MeasureTheory.volume) 0 R)
    (hG.intervalIntegrable (μ := MeasureTheory.volume) R S)
  have hPa := intervalIntegral.integral_add_adjacent_intervals
    (hP.intervalIntegrable (μ := MeasureTheory.volume) 0 R)
    (hP.intervalIntegrable (μ := MeasureTheory.volume) R S)
  simp only [Pi.mul_apply,Pi.pow_apply] at hGa hPa
  change radialScalarForm n z R q f f ≤ radialScalarForm n z S q f f
  rw [radialScalarForm_diag,radialScalarForm_diag]
  linarith

theorem nonnegative_monotone_zero_of_vanishing_bound (E B : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hEn : ∀ R, 0 ≤ R → 0 ≤ E R)
    (hEm : MonotoneOn E (Ici 0)) (hB : Tendsto B atTop (nhds 0))
    (hbound : ∀ᶠ R in atTop, c*E R ≤ B R) :
    ∀ R, 0 ≤ R → E R=0 := by
  intro R hR
  have hle : c*E R ≤ 0 := by
    apply ge_of_tendsto hB
    filter_upwards [hbound,eventually_ge_atTop R] with S hS hRS
    exact (mul_le_mul_of_nonneg_left (hEm hR (hR.trans hRS) hRS) hc.le).trans hS
  exact le_antisymm (by nlinarith) (hEn R hR)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialZeroEnergyDecay
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Zero energy on every finite radius, together with decay, forces a mode to vanish. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialGradientEnergy_constant (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hE : (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2)=0) :
    ∀ r ∈ Icc 0 R, f r=f R := by
  let g := fun r => f r-f R
  have hg : ContDiff ℝ 1 g := hf.sub contDiff_const
  have hd : ∀ r, deriv g r=deriv f r := by
    intro r
    exact ((hf.differentiable (by norm_num) r).hasDerivAt.sub_const (f R)).deriv
  have hEg : (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv g r)^2)=0 := by
    simp only [hd]
    exact hE
  intro r hr
  have h := radialGradientEnergy_zero n z hX hz R (hr.1.trans hr.2) g hg
    (by dsimp [g] <;> ring) hEg r hr
  dsimp [g] at h
  linarith

theorem radialScalarForm_all_zero_of_decay (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (q f : ℝ → ℝ)
    (hqn : ∀ r, 0 ≤ r → 0 ≤ q r) (hf : ContDiff ℝ 1 f)
    (hlim : Tendsto f atTop (nhds 0))
    (hE : ∀ R, 0 ≤ R → radialScalarForm n z R q f f=0) :
    ∀ r, 0 ≤ r → f r=0 := by
  have hG : ∀ R, 0 ≤ R →
      (∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2)=0 := by
    intro R hR
    have hGn : 0 ≤ ∫ r in (0 : ℝ)..R, radialMassDensity n z r*(deriv f r)^2 := by
      apply intervalIntegral.integral_nonneg hR
      intro r hr
      have hr0 := hr.1
      unfold radialMassDensity
      positivity
    have hPn : 0 ≤ ∫ r in (0 : ℝ)..R, radialMassDensity n z r*q r*(f r)^2 := by
      apply intervalIntegral.integral_nonneg hR
      intro r hr
      have hr0 := hr.1
      have hqr := hqn r hr0
      unfold radialMassDensity
      positivity
    have he := hE R hR
    rw [radialScalarForm_diag] at he
    linarith
  intro r hr
  have heq : ∀ᶠ R in atTop, f R=f r := by
    filter_upwards [eventually_ge_atTop r] with R hR
    exact (radialGradientEnergy_constant n z hX hz R f hf (hG R (hr.trans hR)) r
      ⟨hr,hR⟩).symm
  have hconst : Tendsto f atTop (nhds (f r)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [heq] with R hR
    exact hR.symm
  exact tendsto_nhds_unique hconst hlim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularScalarEstimates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialAngularScalarForm_mono (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η : ℝ) (hη : 0 ≤ η)
    (q f : ℝ → ℝ) (hq : Continuous q) (hqn : ∀ r, 0 ≤ r → 0 ≤ q r) (hf : ContDiff ℝ 1 f) :
    MonotoneOn (fun R => radialAngularScalarForm n z η R q f f) (Ici 0) := by
  intro R hR S hS hRS
  exact add_le_add (radialScalarForm_mono n z hX hz q f hq hqn hf hR hS hRS)
    (mul_le_mul_of_nonneg_left
      (radialAngularForm_mono n z hX hz f hf.continuous hR hS hRS) hη)

theorem radialAngularScalarForm_all_zero_of_decay (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η : ℝ) (hη : 0 ≤ η) (q f : ℝ → ℝ)
    (hqn : ∀ r, 0 ≤ r → 0 ≤ q r) (hf : ContDiff ℝ 1 f)
    (hlim : Tendsto f atTop (nhds 0))
    (hE : ∀ R, 0 ≤ R → radialAngularScalarForm n z η R q f f=0) :
    ∀ r, 0 ≤ r → f r=0 := by
  apply radialScalarForm_all_zero_of_decay n z hX hz q f hqn hf hlim
  intro R hR
  have he := hE R hR
  have hA := mul_nonneg hη (radialAngularForm_nonneg n z R hR f)
  have hB := radialScalarForm_nonneg n z R hR q f (fun r hr => hqn r hr.1)
  unfold radialAngularScalarForm at he
  linarith

theorem radialAngularScalarForm_coercive_of_base (n : ℕ) (z : ProfileMatchingBall)
    (η R σ C H : ℝ) (hη : 0 ≤ η) (hR : 0 ≤ R) (hσ : 4 ≤ σ)
    (q dq f : ℝ → ℝ) (hv : ∀ r ∈ Icc 0 R, 0 ≤ radialMatchedVelocityRatio n z r)
    (hbase : (3/4 : ℝ)*radialScalarForm n z R q f f ≤
      σ*radialScalarForm n z R q f f+radialScalarVirial n z R q dq f+C*H) :
    (3/4 : ℝ)*radialAngularScalarForm n z η R q f f ≤
      σ*radialAngularScalarForm n z η R q f f+radialAngularScalarVirial n z η R q dq f+C*H := by
  have hA := mul_le_mul_of_nonneg_left (radialAngularForm_coercive n z R σ hR hσ f hv) hη
  unfold radialAngularScalarForm radialAngularScalarVirial
  nlinarith only [hbase,hA]

theorem radialAngularScalarBoundary_tendsto (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η s t : ℝ) (q f g : ℝ → ℝ)
    (hM : radialMassDensity n z =O[atTop] (fun r : ℝ => r^(11 : ℝ)))
    (hF : radialMassFlux n z =O[atTop] (fun r : ℝ => r^(12 : ℝ)))
    (hq : q =O[atTop] (fun r : ℝ => r^(0 : ℝ)))
    (hK : radialAngularDensity n z =O[atTop] (fun r : ℝ => r^(9 : ℝ)))
    (hf : HasRadialEnergyDecay f) (hg : HasRadialEnergyDecay g) :
    Tendsto (fun R => radialAngularScalarBoundary n z η R s t q f g) atTop (nhds 0) := by
  have hB := radialSpectralBoundary_tendsto n z s t q f g hM hF hq hf hg
  have hA := radialAngularBoundary_tendsto n z hX hz f hf hK
  simpa only [radialAngularScalarBoundary,mul_zero,add_zero] using hB.add (hA.const_mul η)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedHardyBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The uniform Hardy estimate with the actual mass density of matched profiles. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialHardy_comparable_weight_boundary (a R d : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hR : 0 ≤ R) (hd : 0 < d) (μ : ℝ → ℝ) (hμ : Continuous μ)
    (hb : ∀ r ∈ Icc 0 R,
      d*radialHardyWeight a r ≤ μ r ∧ μ r ≤ 144*radialHardyWeight a r)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    d*(∫ r in (0 : ℝ)..R, r^9*μ r*(f r)^2) ≤
      9*(∫ r in (0 : ℝ)..R, r^11*μ r*(deriv f r)^2)+
        36*d*radialHardyFlux a R*(f R)^2 := by
  have hρ := radialHardyWeight_continuous a
  have hfd := hf.continuous_deriv_one
  have hA : Continuous (fun r => r^9*μ r*(f r)^2) := by fun_prop
  have hB : Continuous (fun r => r^11*μ r*(deriv f r)^2) := by fun_prop
  have hAρ : Continuous (fun r => r^9*radialHardyWeight a r*(f r)^2) := by fun_prop
  have hBρ : Continuous (fun r => r^11*radialHardyWeight a r*(deriv f r)^2) := by fun_prop
  have hupper : (∫ r in (0 : ℝ)..R, r^9*μ r*(f r)^2) ≤
      144*(∫ r in (0 : ℝ)..R, r^9*radialHardyWeight a r*(f r)^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR (hA.intervalIntegrable 0 R)
      ((hAρ.const_mul 144).intervalIntegrable 0 R)
    intro r hr
    have hh := mul_le_mul_of_nonneg_left (hb r hr).2
      (mul_nonneg (pow_nonneg hr.1 9) (sq_nonneg (f r)))
    nlinarith [hh]
  have hlower : d*(∫ r in (0 : ℝ)..R, r^11*radialHardyWeight a r*(deriv f r)^2) ≤
      ∫ r in (0 : ℝ)..R, r^11*μ r*(deriv f r)^2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR ((hBρ.const_mul d).intervalIntegrable 0 R)
      (hB.intervalIntegrable 0 R)
    intro r hr
    have hh := mul_le_mul_of_nonneg_left (hb r hr).1
      (mul_nonneg (pow_nonneg hr.1 11) (sq_nonneg (deriv f r)))
    nlinarith [hh]
  have hhardy := radialHardyInequality_boundary a R ha ha1 hR f hf
  have hu := mul_le_mul_of_nonneg_left hupper hd.le
  have hh := mul_le_mul_of_nonneg_left hhardy (by positivity : 0 ≤ 9*d)
  nlinarith

theorem radialMatched_uniform_Hardy_boundary :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ R : ℝ, 0 ≤ R → ∀ f : ℝ → ℝ,
      ContDiff ℝ 1 f →
      d*(∫ r in (0 : ℝ)..R, r^9*‖radialMatchedProfile n z r‖^2*(f r)^2) ≤
        9*(∫ r in (0 : ℝ)..R, r^11*‖radialMatchedProfile n z r‖^2*(deriv f r)^2)+
          36*d*radialHardyFlux (radialShootingA n) R*(f R)^2 := by
  obtain ⟨d,hd,he⟩ := radialMatched_uniform_weight_comparison
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with n hn z hX hz R hR f hf
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have hm : (1 : ℝ) ≤ ((n+radialInnerShootingThreshold : ℕ) : ℝ) := by
    exact_mod_cast radialShootingInner_power_pos n (profileMatchingParameter z)
  have ha1 : radialShootingA n ≤ 1/2 := by
    unfold radialShootingA
    apply (div_le_iff₀ (by linarith : (0 : ℝ)<2*((n+radialInnerShootingThreshold : ℕ) : ℝ))).mpr
    nlinarith
  apply radialHardy_comparable_weight_boundary (radialShootingA n) R d ha.le ha1 hR hd
    (fun r => ‖radialMatchedProfile n z r‖^2)
    ((radialMatchedProfile_differentiable n z hX hz).continuous.norm.pow 2)
    (fun r hr => hn z r hr.1) f hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The transported pressure is absorbed by the actual radial energy form. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_pressure_energy_absorption_boundary :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ R : ℝ, 0 ≤ R → ∀ f : ℝ → ℝ,
      ContDiff ℝ 1 f →
      let μ := fun r => ‖radialMatchedProfile n z r‖^2
      let V := fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n
      let w := radialVelocity (6-2*radialShootingA n) (fun r => ‖radialMatchedProfile n z r‖)
      2*(∫ r in (0 : ℝ)..R, r^11*μ r*(w r*deriv V r)*(f r)^2) ≤
        (∫ r in (0 : ℝ)..R, r^11*μ r*V r*(f r)^2)+
        (∫ r in (0 : ℝ)..R, r^11*μ r*(deriv f r)^2)+
          K*radialHardyFlux (radialShootingA n) R*(f R)^2 := by
  obtain ⟨d,hd,hH⟩ := radialMatched_uniform_Hardy_boundary
  let ε := min (1/2 : ℝ) (d/18)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hd (by norm_num))
  have hε1 : ε ≤ 1/2 := min_le_left _ _
  have hεd : 18*ε ≤ d := by
    have h := min_le_right (1/2 : ℝ) (d/18)
    dsimp [ε]
    linarith
  refine ⟨4*d,by positivity,?_⟩
  filter_upwards [hH,radialMatched_pressure_form_small ε hε]
    with n hn hs z hX hz R hR f hf
  let μ := fun r => ‖radialMatchedProfile n z r‖^2
  let V := fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
    radialShootingA n
  let w := radialVelocity (6-2*radialShootingA n) (fun r => ‖radialMatchedProfile n z r‖)
  let A := fun r => r^9*μ r*(f r)^2
  let B := fun r => r^11*μ r*(deriv f r)^2
  let P := fun r => r^11*μ r*V r*(f r)^2
  let T := fun r => r^11*μ r*(w r*deriv V r)*(f r)^2
  have hQ := (radialMatchedProfile_differentiable n z hX hz).continuous
  have hμ : Continuous μ := hQ.norm.pow 2
  have hV : Continuous V := (hQ.norm.pow _).div_const _
  have hfd := hf.continuous_deriv_one
  have hT0 : ContinuousOn (fun r => w r*deriv V r) (Icc 0 R) :=
    radialMatchedPressureTransport_continuousOn n z hX hz R
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hBc : Continuous B := by dsimp [B]; fun_prop
  have hPc : Continuous P := by dsimp [P]; fun_prop
  have hTc : ContinuousOn T (Icc 0 R) := by
    exact ((continuous_id.pow 11).continuousOn.mul hμ.continuousOn).mul hT0 |>.mul
      (hf.continuous.pow 2).continuousOn
  have hAi := hAc.intervalIntegrable (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := R)
  have hPi := hPc.intervalIntegrable (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := R)
  have hTi := hTc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hR
  have hpoint : ∀ r ∈ Icc 0 R, T r ≤ ε*(P r+A r) := by
    intro r hr
    have hh := mul_le_mul_of_nonneg_right (hs z hX hz r hr.1)
      (mul_nonneg (mul_nonneg (pow_nonneg hr.1 9) (sq_nonneg ‖radialMatchedProfile n z r‖))
        (sq_nonneg (f r)))
    change r^2*(w r*deriv V r)*(r^9*μ r*(f r)^2) ≤
      ε*(r^2*V r+1)*(r^9*μ r*(f r)^2) at hh
    dsimp [T,P,A]
    first | (convert hh using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))
  have hbound := intervalIntegral.integral_mono_on hR hTi ((hPi.add hAi).const_mul ε) hpoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hPi hAi] at hbound
  have hhardy := hn z hX hz R hR f hf
  change d*(∫ r in (0 : ℝ)..R, A r) ≤ 9*(∫ r in (0 : ℝ)..R, B r)+
    36*d*radialHardyFlux (radialShootingA n) R*(f R)^2 at hhardy
  have hAn : 0 ≤ ∫ r in (0 : ℝ)..R, A r :=
    intervalIntegral.integral_nonneg hR (fun r hr => by
      have hr0 : 0 ≤ r := hr.1
      dsimp [A,μ]
      positivity)
  have hPn : 0 ≤ ∫ r in (0 : ℝ)..R, P r :=
    intervalIntegral.integral_nonneg hR (fun r hr => by
      have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
      have hr0 : 0 ≤ r := hr.1
      dsimp [P,μ,V]
      positivity)
  have hsmallA := mul_le_mul_of_nonneg_right hεd hAn
  have hsmallP := mul_le_mul_of_nonneg_right hε1 hPn
  change 2*(∫ r in (0 : ℝ)..R, T r) ≤
    (∫ r in (0 : ℝ)..R, P r)+(∫ r in (0 : ℝ)..R, B r)+
      (4*d)*radialHardyFlux (radialShootingA n) R*(f R)^2
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoercivityBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The upper-half-plane coercivity estimate with a controlled boundary trace. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialScalarForm_coercive_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R σ K H : ℝ) (hR : 0 ≤ R) (hσ : 4 ≤ σ)
    (q dq f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hq : ∀ r ∈ Icc 0 R, 0 ≤ q r)
    (hw : ∀ r ∈ Icc 0 R, 0 ≤ deriv (radialMatchedVelocity n z) r)
    (hsmall : 2*(∫ r in (0 : ℝ)..R, radialMassFlux n z r*dq r*(f r)^2) ≤
      radialScalarForm n z R q f f+K*H) :
    (3/4 : ℝ)*radialScalarForm n z R q f f ≤
      σ*radialScalarForm n z R q f f+radialScalarVirial n z R q dq f+(K/4)*H := by
  have hD := radialDrift_integral_lower n z hX hz R hR f hf hw
  have hE := radialScalarForm_nonneg n z R hR q f hq
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have hcoef : 1 ≤ σ-(6-2*radialShootingA n)/2 := by linarith
  have hbound := mul_le_mul_of_nonneg_right hcoef hE
  rw [radialScalarForm_diag] at hbound hsmall hE ⊢
  unfold radialScalarVirial
  nlinarith

theorem radialMatched_spectral_coercivity_boundary :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ R σ : ℝ, 0 ≤ R → 4 ≤ σ →
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      (3/4 : ℝ)*radialScalarForm n z R (radialSpectralPressure n z) f f ≤
        σ*radialScalarForm n z R (radialSpectralPressure n z) f f+
          radialScalarVirial n z R (radialSpectralPressure n z)
            (deriv (radialSpectralPressure n z)) f+
          C*radialHardyFlux (radialShootingA n) R*(f R)^2 := by
  obtain ⟨c,hc,hW⟩ := radialMatched_uniform_deformation
  obtain ⟨K,hK,hP⟩ := radialMatched_pressure_energy_absorption_boundary
  refine ⟨K/4,by positivity,?_⟩
  filter_upwards [hW,hP] with n hwn hpn z hX hz R σ hR hσ f hf
  have hh := radialScalarForm_coercive_boundary n z hX hz R σ K
    (radialHardyFlux (radialShootingA n) R*(f R)^2) hR hσ
    (radialSpectralPressure n z) (deriv (radialSpectralPressure n z)) f hf
  apply (show (3/4 : ℝ)*radialScalarForm n z R (radialSpectralPressure n z) f f ≤
      σ*radialScalarForm n z R (radialSpectralPressure n z) f f+
        radialScalarVirial n z R (radialSpectralPressure n z)
          (deriv (radialSpectralPressure n z)) f+
        (K/4)*(radialHardyFlux (radialShootingA n) R*(f R)^2) from ?_).trans_eq (by ring)
  apply hh
  · intro r _
    have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
    unfold radialSpectralPressure
    positivity
  · intro r hr
    exact hc.le.trans (hwn z hX hz r hr.1).1
  · have h := hpn z hX hz R hR f hf
    dsimp only at h
    rw [radialScalarForm_diag]
    delta radialSpectralPressure
    have he := h.trans_eq (show
      (∫ r in (0 : ℝ)..R, r^11*‖radialMatchedProfile n z r‖^2*
        (‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/radialShootingA n)*(f r)^2)+
      (∫ r in (0 : ℝ)..R, r^11*‖radialMatchedProfile n z r‖^2*(deriv f r)^2)+
        K*radialHardyFlux (radialShootingA n) R*(f R)^2=
      (∫ r in (0 : ℝ)..R, r^11*‖radialMatchedProfile n z r‖^2*(deriv f r)^2)+
      (∫ r in (0 : ℝ)..R, r^11*‖radialMatchedProfile n z r‖^2*
        (‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/radialShootingA n)*(f r)^2)+
        K*(radialHardyFlux (radialShootingA n) R*(f R)^2) by ring)
    simpa only [radialMassDensity,radialMassFlux,mul_assoc] using he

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

theorem radialSpectralPressure_nonneg (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) :
    0 ≤ radialSpectralPressure n z r := by
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  unfold radialSpectralPressure
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularUpperExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem radialMatched_angular_upper_exclusion :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ η σ τ : ℝ, 0 ≤ η → 4 ≤ σ →
      ∀ f : Fin 4 → ℝ → ℝ, (∀ j, ContDiff ℝ 2 (f j)) →
      (∀ j, HasRadialEnergyDecay (f j)) → HasAngularSpectralSystem n z η σ τ f →
      ∀ j r, 0 ≤ r → f j r=0 := by
  obtain ⟨C,_hC,hC⟩ := radialMatched_spectral_coercivity_boundary
  obtain ⟨c,hc,hW⟩ := radialMatched_uniform_deformation
  filter_upwards [hC,hW,radialMatched_weight_bigO,radialMatched_angular_density_bigO] with n hCn hWn hBn hKn z hX hz η σ τ hη hσ f hf hd hs
  let q := radialSpectralPressure n z
  let E0 := fun R => radialAngularScalarForm n z η R q (f 0) (f 0)
  let E1 := fun R => radialAngularScalarForm n z η R q (f 1) (f 1)
  let E2 := fun R => radialAngularScalarForm n z η R (fun _ => 0) (f 2) (f 2)
  let E3 := fun R => radialAngularScalarForm n z η R (fun _ => 0) (f 3) (f 3)
  let E := fun R => E0 R+E1 R+E2 R+E3 R
  let B0 := fun R => radialAngularScalarBoundary n z η R σ (-τ) q (f 0) (f 1)
  let B1 := fun R => radialAngularScalarBoundary n z η R σ τ q (f 1) (f 0)
  let B2 := fun R => radialAngularScalarBoundary n z η R σ (-τ) (fun _ => 0) (f 2) (f 3)
  let B3 := fun R => radialAngularScalarBoundary n z η R σ τ (fun _ => 0) (f 3) (f 2)
  let H0 := fun R => radialHardyFlux (radialShootingA n) R*(f 0 R)^2
  let H1 := fun R => radialHardyFlux (radialShootingA n) R*(f 1 R)^2
  let B := fun R => C*H0 R+C*H1 R-(B0 R+B1 R+B2 R+B3 R)
  have hq := radialSpectralPressure_continuous n z hX hz
  have hqn : ∀ r, 0 ≤ r → 0 ≤ q r := fun r _ => radialSpectralPressure_nonneg n z r
  have hf1 (j : Fin 4) : ContDiff ℝ 1 (f j) := (hf j).of_le (by norm_num)
  have hE0 : ∀ R, 0 ≤ R → 0 ≤ E0 R := fun R hR =>
    radialAngularScalarForm_nonneg n z η R hη hR q (f 0) (fun r hr => hqn r hr.1)
  have hE1 : ∀ R, 0 ≤ R → 0 ≤ E1 R := fun R hR =>
    radialAngularScalarForm_nonneg n z η R hη hR q (f 1) (fun r hr => hqn r hr.1)
  have hE2 : ∀ R, 0 ≤ R → 0 ≤ E2 R := fun R hR =>
    radialAngularScalarForm_nonneg n z η R hη hR (fun _ => 0) (f 2) (fun _ _ => le_rfl)
  have hE3 : ∀ R, 0 ≤ R → 0 ≤ E3 R := fun R hR =>
    radialAngularScalarForm_nonneg n z η R hη hR (fun _ => 0) (f 3) (fun _ _ => le_rfl)
  have hEn : ∀ R, 0 ≤ R → 0 ≤ E R := fun R hR =>
    add_nonneg (add_nonneg (add_nonneg (hE0 R hR) (hE1 R hR)) (hE2 R hR)) (hE3 R hR)
  have hEm : MonotoneOn E (Ici 0) :=
    (((radialAngularScalarForm_mono n z hX hz η hη q (f 0) hq hqn (hf1 0)).add
      (radialAngularScalarForm_mono n z hX hz η hη q (f 1) hq hqn (hf1 1))).add
      (radialAngularScalarForm_mono n z hX hz η hη (fun _ => 0) (f 2) continuous_const
        (fun _ _ => le_rfl) (hf1 2))).add
      (radialAngularScalarForm_mono n z hX hz η hη (fun _ => 0) (f 3) continuous_const
        (fun _ _ => le_rfl) (hf1 3))
  obtain ⟨hM,hF,hP,hH⟩ := hBn z hX hz
  have hzero : (fun _ : ℝ => (0 : ℝ)) =O[atTop] (fun r : ℝ => r^(0 : ℝ)) :=
    isBigO_zero _ _
  have hB0 : Tendsto B0 atTop (nhds 0) :=
    radialAngularScalarBoundary_tendsto n z hX hz η σ (-τ) q (f 0) (f 1) hM hF hP (hKn z) (hd 0) (hd 1)
  have hB1 : Tendsto B1 atTop (nhds 0) :=
    radialAngularScalarBoundary_tendsto n z hX hz η σ τ q (f 1) (f 0) hM hF hP (hKn z) (hd 1) (hd 0)
  have hB2 : Tendsto B2 atTop (nhds 0) :=
    radialAngularScalarBoundary_tendsto n z hX hz η σ (-τ) (fun _ => 0) (f 2) (f 3) hM hF hzero (hKn z) (hd 2) (hd 3)
  have hB3 : Tendsto B3 atTop (nhds 0) :=
    radialAngularScalarBoundary_tendsto n z hX hz η σ τ (fun _ => 0) (f 3) (f 2) hM hF hzero (hKn z) (hd 3) (hd 2)
  have hH0 : Tendsto H0 atTop (nhds 0) := radialHardyBoundary_tendsto _ _ hH (hd 0)
  have hH1 : Tendsto H1 atTop (nhds 0) := radialHardyBoundary_tendsto _ _ hH (hd 1)
  have hB : Tendsto B atTop (nhds 0) := by
    simpa only [mul_zero,add_zero,sub_zero] using
      ((hH0.const_mul C).add (hH1.const_mul C)).sub (((hB0.add hB1).add hB2).add hB3)
  have hbound : ∀ R, 0 ≤ R → (3/4 : ℝ)*E R ≤ B R := by
    intro R hR
    have hv : ∀ r ∈ Icc 0 R, 0 ≤ radialMatchedVelocityRatio n z r :=
      fun r hr => hc.le.trans (hWn z hX hz r hr.1).2
    have hbase0 := hCn z hX hz R σ hR hσ (f 0) (hf1 0)
    have hbase1 := hCn z hX hz R σ hR hσ (f 1) (hf1 1)
    have h0 := radialAngularScalarForm_coercive_of_base n z η R σ C (H0 R) hη hR hσ
      q (deriv q) (f 0) hv (by simpa only [H0,mul_assoc] using hbase0)
    have h1 := radialAngularScalarForm_coercive_of_base n z η R σ C (H1 R) hη hR hσ
      q (deriv q) (f 1) hv (by simpa only [H1,mul_assoc] using hbase1)
    have hnonpress (j : Fin 4) := radialScalarForm_coercive n z hX hz R σ hR hσ
      (fun _ => 0) (fun _ => 0) (f j) (hf1 j) (fun _ _ => le_rfl)
      (fun r hr => hc.le.trans (hWn z hX hz r hr.1).1)
      (by simpa only [mul_zero,zero_mul,intervalIntegral.integral_zero] using
        radialScalarForm_nonneg n z R hR (fun _ => 0) (f j) (fun _ _ => le_rfl))
    have h2 := radialAngularScalarForm_coercive_of_base n z η R σ 0 0 hη hR hσ
      (fun _ => 0) (fun _ => 0) (f 2) hv (by simpa using hnonpress 2)
    have h3 := radialAngularScalarForm_coercive_of_base n z η R σ 0 0 hη hR hσ
      (fun _ => 0) (fun _ => 0) (f 3) hv (by simpa using hnonpress 3)
    simp only [mul_zero,add_zero] at h2 h3
    have he := radialAngularComplexSpectral_energy_boundary n z hX hz η R σ τ hR
      q (deriv q) (fun _ => 0) (fun _ => 0) hq.continuousOn
      (radialSpectralPressure_deriv_continuousOn n z hX hz R) continuousOn_const continuousOn_const
      (fun r _ => radialSpectralPressure_hasDerivAt n z hX hz r)
      (fun r _ => hasDerivAt_const r 0) f hf (fun r hr => hs r hr.1)
    dsimp only [E,E0,E1,E2,E3,B,B0,B1,B2,B3,H0,H1,q]
    linarith only [h0,h1,h2,h3,he]
  have hEZ := nonnegative_monotone_zero_of_vanishing_bound E B (3/4) (by norm_num)
    hEn hEm hB (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => hbound R hR)
  have hlim (j : Fin 4) : Tendsto (f j) atTop (nhds 0) :=
    (hd j).1.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<8))
  have hZ0 : ∀ R, 0 ≤ R → E0 R=0 := by
    intro R hR
    have he := hEZ R hR
    dsimp only [E] at he
    linarith [hE0 R hR,hE1 R hR,hE2 R hR,hE3 R hR]
  have hZ1 : ∀ R, 0 ≤ R → E1 R=0 := by
    intro R hR
    have he := hEZ R hR
    dsimp only [E] at he
    linarith [hE0 R hR,hE1 R hR,hE2 R hR,hE3 R hR]
  have hZ2 : ∀ R, 0 ≤ R → E2 R=0 := by
    intro R hR
    have he := hEZ R hR
    dsimp only [E] at he
    linarith [hE0 R hR,hE1 R hR,hE2 R hR,hE3 R hR]
  have hZ3 : ∀ R, 0 ≤ R → E3 R=0 := by
    intro R hR
    have he := hEZ R hR
    dsimp only [E] at he
    linarith [hE0 R hR,hE1 R hR,hE2 R hR,hE3 R hR]
  intro j
  fin_cases j
  · exact radialAngularScalarForm_all_zero_of_decay n z hX hz η hη q (f 0) hqn (hf1 0) (hlim 0) hZ0
  · exact radialAngularScalarForm_all_zero_of_decay n z hX hz η hη q (f 1) hqn (hf1 1) (hlim 1) hZ1
  · exact radialAngularScalarForm_all_zero_of_decay n z hX hz η hη (fun _ => 0) (f 2)
      (fun _ _ => le_rfl) (hf1 2) (hlim 2) hZ2
  · exact radialAngularScalarForm_all_zero_of_decay n z hX hz η hη (fun _ => 0) (f 3)
      (fun _ _ => le_rfl) (hf1 3) (hlim 3) hZ3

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGaugeAngular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The real angular system of the actual complex gauge equation -/

open Set Filter Topology Asymptotics
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem homogeneousCoordinate_derivatives (F : ℝ → ℂ) (hF : ContDiff ℝ 2 F)
    (L : ℂ →L[ℝ] ℝ) :
    deriv (fun r => L (F r)) = (fun r => L (deriv F r)) ∧
      deriv (deriv (fun r => L (F r))) = (fun r => L (deriv (deriv F) r)) := by
  have hd : deriv (fun r => L (F r)) = (fun r => L (deriv F r)) := by
    funext r
    exact (L.hasFDerivAt.comp_hasDerivAt r
      (hF.differentiable (by norm_num) r).hasDerivAt).deriv
  refine ⟨hd, ?_⟩
  rw [hd]
  funext r
  exact (L.hasFDerivAt.comp_hasDerivAt r
    ((hF.deriv' (n := 1)).differentiable (by norm_num) r).hasDerivAt).deriv

private theorem gauge_angular_action (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (eta : ℝ) (q f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
    radialAngularScalarAction n z eta q f r = radialMassDensity n z r *
      (-deriv (deriv f) r - (11 / r + 2 * (deriv (radialMatchedProfile n z) r /
        radialMatchedProfile n z r).re) * deriv f r + (q r + eta / r ^ 2) * f r) := by
  have ha : radialAngularDensity n z r = radialMassDensity n z r / r ^ 2 := by
    unfold radialAngularDensity radialMassDensity
    field_simp [hr.ne']
  rw [radialAngularScalarAction, radialScalarAction,
    radialMassLaplacian_logarithmic n z hX f r hr, ha]
  ring

private theorem gauge_coefficients_real (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (r : ℝ) (hr : 0 < r) :
    let Q := radialMatchedEvenProfile n z
    (11 / (r : ℂ) + deriv Q r / Q r + star (deriv Q r) / star (Q r) =
      ((11 / r + 2 * (deriv (radialMatchedProfile n z) r / radialMatchedProfile n z r).re : ℝ) : ℂ)) ∧
    ((r : ℂ) / 2 - Complex.I * (deriv Q r / Q r - star (deriv Q r) / star (Q r)) =
      (radialMatchedVelocity n z r : ℂ)) ∧
    (2 * ((n + radialInnerShootingThreshold : ℕ) : ℂ) *
      ((‖Q r‖ ^ (2 * (n + radialInnerShootingThreshold)) : ℝ) : ℂ) =
      (radialSpectralPressure n z r : ℂ)) := by
  intro Q
  have he := radialMatchedEvenProfile_eventuallyEq n z r hr
  have hmass (q dq : ℂ) : dq / q + star dq / star q = ((2 * (dq / q).re : ℝ) : ℂ) := by
    rw [← star_div₀]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    · ring
    · ring
  have hpress : 2 * ((n + radialInnerShootingThreshold : ℕ) : ℝ) *
      ‖Q r‖ ^ (2 * (n + radialInnerShootingThreshold)) = radialSpectralPressure n z r := by
    have ha := radialShootingA_power n (profileMatchingParameter z)
    have han := (radialShootingA_bounds n (profileMatchingParameter z)).1.ne'
    dsimp only [radialSpectralPressure]
    rw [show Q r = radialMatchedProfile n z r from he.eq_of_nhds]
    apply (eq_div_iff han).2
    calc
      _ = (2 * radialShootingA n * ((n + radialInnerShootingThreshold : ℕ) : ℝ)) *
          ‖radialMatchedProfile n z r‖ ^ (2 * (n + radialInnerShootingThreshold)) := by ring
      _ = _ := by rw [ha, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Q]
    rw [add_assoc, hmass, he.eq_of_nhds, he.deriv_eq]
    push_cast; rfl
  · dsimp only [Q]
    rw [spectralLogGauge_transport, he.eq_of_nhds, he.deriv_eq,
      radialMatchedVelocity_formula n z hX hz r hr]
    rfl
  · exact_mod_cast hpress

theorem homogeneousGauge_angular_system (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (eta : ℝ) (lam : ℂ)
    (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeEigenpair (n + radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) (eta : ℂ) lam f g) :
    HasAngularSpectralSystem n z eta lam.re lam.im (homogeneousGaugeRealChannels f g) := by
  obtain ⟨hfr, hfrr⟩ := homogeneousCoordinate_derivatives f hf Complex.reCLM
  obtain ⟨hfi, hfii⟩ := homogeneousCoordinate_derivatives f hf Complex.imCLM
  obtain ⟨hgr, hgrr⟩ := homogeneousCoordinate_derivatives g hg Complex.reCLM
  obtain ⟨hgi, hgii⟩ := homogeneousCoordinate_derivatives g hg Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hfr hfrr hfi hfii hgr hgrr hgi hgii
  intro r hr
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp [homogeneousGaugeRealChannels, radialAngularScalarAction, radialScalarAction,
      radialMassLaplacian, radialMassDensity, radialMassSlope, radialAngularDensity]
  obtain ⟨hB, hW, hP⟩ := gauge_coefficients_real n z hX hz r hr
  obtain ⟨h1, h2⟩ := he r hr
  rw [hB, hW] at h1 h2
  rw [hP] at h2
  have heta : (eta : ℂ) / (r : ℂ) ^ 2 = ((eta / r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [heta] at h1 h2
  have h1r := congrArg Complex.re h1
  have h1i := congrArg Complex.im h1
  have h2r := congrArg Complex.re h2
  have h2i := congrArg Complex.im h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1r h1i h2r h2i
  dsimp only [homogeneousGaugeRealChannels, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at *
  simp only [gauge_angular_action n z hX eta _ _ r hr, radialSpectralTest,
    hfrr, hfii, hgrr, hgii]
  simp only [hfr, hfi, hgr, hgi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination radialMassDensity n z r * h2r
  · linear_combination radialMassDensity n z r * h2i
  · linear_combination -radialMassDensity n z r * h1r
  · linear_combination -radialMassDensity n z r * h1i

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAngularUpper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual bounded finite-energy radial eigenmodes have real part below four -/

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem homogeneous_matched_angular_upper :
    ∀ᶠ n : ℕ in atTop, ∀ z : ProfileMatchingBall,
    HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
    radialMatchingMap n z = 0 → ∀ eta : ℝ, 0 ≤ eta → ∀ N : ℕ, 7 ≤ N →
    ∀ lam : ℂ, 4 ≤ lam.re → ∀ F G : ℝ → ℂ,
    ContDiff ℝ 2 F → ContDiff ℝ 2 G →
    IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold)
      (radialMatchedProfile n z) (eta : ℂ) lam F G →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖(F r, G r)‖ ≤ M) →
    IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N F r‖ ^ 2) (Ioi 0) →
    IntegrableOn (fun r => r ^ 11 * ‖iteratedDeriv N G r‖ ^ 2) (Ioi 0) →
    ∀ r, 0 ≤ r → F r = 0 ∧ G r = 0 := by
  filter_upwards [radialMatched_angular_upper_exclusion] with n hn z hX hz eta heta N hN
    lam hlam F G hF hG he hbounded hL2F hL2G
  let ν := radialShootingNu (n + radialInnerShootingThreshold) z
  have hm : 1 ≤ n + radialInnerShootingThreshold := by
    have := radialShootingInner_power_pos n (profileMatchingParameter z)
    omega
  obtain ⟨Yp, hYp⟩ := canonical_holomorphic_circular_allOrders ν ν (star ν) (eta : ℂ)
    (radialShootingM z) (n + radialInnerShootingThreshold) hm (Real.log innerBoundaryRadius)
    hX (radialShootingM_ne_zero z) (1, 0)
  obtain ⟨Ym, hYm⟩ := canonical_holomorphic_circular_allOrders ν ν (star ν) (eta : ℂ)
    (radialShootingM z) (n + radialInnerShootingThreshold) hm (Real.log innerBoundaryRadius)
    hX (radialShootingM_ne_zero z) (0, 1)
  obtain ⟨f, g, hf, hg, u, _, _, _, _, hpair, _⟩ :=
    radialMatchedGaugeJet 2 (by norm_num) n 0 z hX hz 1 (by norm_num) F G hF hG
  have hdec := homogeneous_matched_gauge_decay n z hX hz (eta : ℂ) N hN lam hlam
    F G hF hG he hbounded hL2F hL2G Yp Ym hYp hYm f g hf hg hpair
  have heq := homogeneousGauge_angular_system n z hX hz eta lam f g hf hg
    (radialMatchedGauge_equation n z hX hz (eta : ℂ) lam F G f g hf hg hpair he)
  have hc : ∀ j, ContDiff ℝ 2 (homogeneousGaugeRealChannels f g j) := by
    intro j
    fin_cases j
    · exact Complex.reCLM.contDiff.comp hf
    · exact Complex.imCLM.contDiff.comp hf
    · exact Complex.reCLM.contDiff.comp hg
    · exact Complex.imCLM.contDiff.comp hg
  have hd : ∀ j, HasRadialEnergyDecay (homogeneousGaugeRealChannels f g j) := by
    intro j
    fin_cases j
    · exact hdec.1 Complex.reCLM
    · exact hdec.1 Complex.imCLM
    · exact hdec.2 Complex.reCLM
    · exact hdec.2 Complex.imCLM
  have hzall := hn z hX hz eta lam.re lam.im heta hlam (homogeneousGaugeRealChannels f g) hc hd heq
  intro r hr
  have hfr : (f r).re = 0 := hzall 0 r hr
  have hfi : (f r).im = 0 := hzall 1 r hr
  have hgr : (g r).re = 0 := hzall 2 r hr
  have hgi : (g r).im = 0 := hzall 3 r hr
  have hf0 : f r = 0 := Complex.ext (by simpa using hfr) (by simpa using hfi)
  have hg0 : g r = 0 := Complex.ext (by simpa using hgr) (by simpa using hgi)
  have hp := hpair r
  rw [hf0, hg0] at hp
  simpa only [mul_zero, add_zero, sub_zero, Prod.mk.injEq, eq_comm] using hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralUpper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real-part bound applies directly to the actual nonzero radial modes. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSpectralMode_re_lt_four_oai :
    ∀ᶠ n : ℕ in atTop, ∀ z : ProfileMatchingBall,
      HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
        (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius) →
      radialMatchingMap n z=0 → ∀ ell N : ℕ, 7≤N → ∀ lam : ℂ,
      RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
        (n+radialInnerShootingThreshold) N (radialMatchedProfile n z)
        ((ell : ℂ)*(ell+10)) lam → lam.re<4 := by
  filter_upwards [homogeneous_matched_angular_upper] with n hn z hX hz ell N hN lam mode
  by_contra h
  have hη : (((ell : ℝ)*(ell+10) : ℝ) : ℂ)=(ell : ℂ)*(ell+10) := by push_cast; rfl
  have hzero := hn z hX hz ((ell : ℝ)*(ell+10)) (by positivity) N hN lam
    (not_lt.mp h) mode.first mode.second mode.first_c2 mode.second_c2
    (by simpa only [hη] using mode.equation) mode.bounded mode.first_top mode.second_top
  obtain ⟨r,hr,hne⟩ := mode.nonzero
  exact hne.elim (fun hf => hf (hzero r hr.le).1) (fun hg => hg (hzero r hr.le).2)

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedSpectralMode_re_lt_four_oai := @OAI.DefocusingNLS.radialMatchedSpectralMode_re_lt_four_oai
