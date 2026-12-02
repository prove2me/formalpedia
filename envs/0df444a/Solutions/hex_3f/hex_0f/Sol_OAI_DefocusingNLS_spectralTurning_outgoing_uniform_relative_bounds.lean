-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralTurning_outgoing_uniform_relative_bounds
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:32:40.549444+00:00
-- url     : https://prove2.me/submissions/d7026833-5a62-47d8-809f-a56ccb669a36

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
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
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
import Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002
import Theorems.hex_cb.hex_ff.Thm_OAI_DefocusingNLS_spectralTurning_outgoing_growing_connection

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Monotonicity and the uniformly oscillatory remote region of the actual
Liouville frequency.  These are the geometric inputs to outgoing transfer. -/

open Set
namespace DefocusingNLS

theorem homogeneousSpectralLocalizationFrequency_hasDerivAt
    (h b eta omega r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationFrequency h b eta omega)
      (r / 8 + 2 * (eta + 99 / 4) / r^3) r := by
  have hs := ((hasDerivAt_id r).pow 2).div_const 16
  have hi := (((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr.ne')).const_mul
    (eta + 99 / 4)
  refine ((((hs.add_const b).sub_const (h * omega)).sub hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [homogeneousSpectralLocalizationFrequency, div_eq_mul_inv,
      Pi.sub_apply, Pi.pow_apply, Pi.inv_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq]
    field_simp [hr.ne']
    ring

theorem homogeneousSpectralLocalizationFrequency_strictMono
    (h b eta omega : ℝ) (heta : 0 ≤ eta) :
    StrictMonoOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Ioi 0) := by
  have hd := homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    have hr0 : 0 < r := by simpa only [interior_Ioi, mem_Ioi] using hr
    rw [(hd r hr0).deriv]
    positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationWKB
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact residual of the scalar WKB logarithmic derivative.  The same
identity covers both exponential and oscillatory outer intervals. -/

namespace DefocusingNLS

theorem homogeneousSpectralWKBLog_identity (chi p v w : ℂ) (hp : p ≠ 0) :
    (chi * v - w / (2 * p) + v^2 / (2 * p^2)) +
        homogeneousSpectralWKBLog chi p v ^ 2 =
      chi^2 * p^2 + homogeneousSpectralWKBResidual p v w := by
  dsimp only [homogeneousSpectralWKBLog, homogeneousSpectralWKBResidual]
  field_simp [hp]
  ring

theorem homogeneousSpectralWKBLog_hasDerivAt
    (chi : ℂ) (p v : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r ≠ 0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r) :
    HasDerivAt (fun t => homogeneousSpectralWKBLog chi (p t) (v t))
      (chi * v r - w / (2 * p r) + (v r)^2 / (2 * (p r)^2)) r := by
  have hd := (hp.const_mul chi).sub ((hv.div hp hp0).div_const 2)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    change chi*p t-v t/(2*p t)=chi*p t-(v t/p t)/2
    ring
  · field_simp [hp0]
    ring

theorem homogeneousSpectralWKB_acceleration
    (chi : ℂ) (p v U : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r ≠ 0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r)
    (hU : HasDerivAt U (homogeneousSpectralWKBLog chi (p r) (v r) * U r) r) :
    HasDerivAt (fun t => homogeneousSpectralWKBLog chi (p t) (v t) * U t)
      ((chi^2 * (p r)^2 + homogeneousSpectralWKBResidual (p r) (v r) w) * U r) r := by
  have hd := (homogeneousSpectralWKBLog_hasDerivAt chi p v w r hp0 hp hv).mul hU
  apply hd.congr_deriv
  have he := homogeneousSpectralWKBLog_identity chi (p r) (v r) w hp0
  linear_combination he * U r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralIntegralGronwall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The variable-coefficient integral estimate needed for the WKB residual.
Only its integral, rather than its supremum times the interval length, enters. -/

open Set MeasureTheory
namespace DefocusingNLS

private theorem primitive_deriv (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (r : ℝ) (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ t in a..s, f t) (f r) r := by
  have hi : IntervalIntegrable f volume a r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le))
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) r hr)
    (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))

private theorem primitive_continuous (a b : ℝ) (hab : a≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ t in a..s, f t) (Icc a b) := by
  have hi : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable_of_Icc hab hf
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show a ∈ uIcc a b from left_mem_uIcc)
  rwa [uIcc_of_le hab] at hc

theorem spectral_integral_gronwall (a b A : ℝ) (hab : a≤ b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg0 : ∀ r ∈ Icc a b, 0≤ g r)
    (hbound : ∀ r ∈ Icc a b, f r≤ A+∫ t in a..r, g t*f t) :
    ∀ r ∈ Icc a b, f r≤ A*Real.exp (∫ t in a..r, g t) := by
  let P := fun r => ∫ t in a..r, g t
  let F := fun r => A+∫ t in a..r, g t*f t
  let Z := fun r => Real.exp (-P r)*F r
  have hPc : ContinuousOn P (Icc a b) := primitive_continuous a b hab g hg
  have hFc : ContinuousOn F (Icc a b) := continuousOn_const.add
    (primitive_continuous a b hab _ (hg.mul hf))
  have hZc : ContinuousOn Z (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hPc.neg).mul hFc
  have hZD (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt Z (Real.exp (-P r)*g r*(f r-F r)) r := by
    have hp := primitive_deriv a b g hg r hr
    have hF := (primitive_deriv a b _ (hg.mul hf) r hr).const_add A
    apply (hp.neg.exp.mul hF).congr_deriv
    dsimp only [F,P,Pi.neg_apply,Pi.mul_apply]
    ring
  have hanti : AntitoneOn Z (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hZc
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      exact (hZD r hr').differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      rw [(hZD r hr').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (hg0 r ⟨hr'.1.le,hr'.2.le⟩))
        (sub_nonpos.mpr (hbound r ⟨hr'.1.le,hr'.2.le⟩))
  intro r hr
  have hz := hanti ⟨le_rfl,hab⟩ hr hr.1
  have hza : Z a=A := by simp only [Z,P,F,intervalIntegral.integral_same,neg_zero,Real.exp_zero,add_zero,one_mul]
  rw [hza] at hz
  have hmul : F r≤ A*Real.exp (P r) := by
    have hh := mul_le_mul_of_nonneg_left hz (Real.exp_pos (P r)).le
    have he : Real.exp (P r)*Real.exp (-P r)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    change Real.exp (P r)*(Real.exp (-P r)*F r)≤ Real.exp (P r)*A at hh
    rw [← mul_assoc,he,one_mul] at hh
    simpa only [mul_comm] using hh
  exact (hbound r hr).trans hmul

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralActionGronwall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Remove the same-channel action before applying Gronwall. This keeps the
integral of the WKB residual, rather than the length of the whole shell. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_action_gronwall (a b A : ℝ) (hab : a≤ b) (X g H : ℝ → ℝ)
    (hX : ContinuousOn X (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hH : ContinuousOn H (Icc a b)) (hg0 : ∀ r ∈ Icc a b, 0≤ g r)
    (hbound : ∀ r ∈ Icc a b,
      X r≤ A*Real.exp (H r)+∫ t in a..r, g t*Real.exp (H r-H t)*X t) :
    ∀ r ∈ Icc a b, X r≤ A*Real.exp (H r+∫ t in a..r, g t) := by
  let Y := fun r => Real.exp (-H r)*X r
  have hY : ContinuousOn Y (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hH.neg).mul hX
  have hprod (r t : ℝ) :
      Real.exp (-H r)*(g t*Real.exp (H r-H t)*X t)=g t*Y t := by
    have he : Real.exp (-H r)*Real.exp (H r-H t)=Real.exp (-H t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [Y]
    calc
      _ = g t*(Real.exp (-H r)*Real.exp (H r-H t))*X t := by ring
      _ = _ := by rw [he]; ring
  have hYbound (r : ℝ) (hr : r ∈ Icc a b) : Y r≤ A+∫ t in a..r, g t*Y t := by
    have hb := mul_le_mul_of_nonneg_left (hbound r hr) (Real.exp_pos (-H r)).le
    have he : Real.exp (-H r)*Real.exp (H r)=1 := by
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    change Y r≤ _ at hb
    calc
      Y r ≤ Real.exp (-H r)*(A*Real.exp (H r)+∫ t in a..r, g t*Real.exp (H r-H t)*X t) := hb
      _ = A+∫ t in a..r, g t*Y t := by
        rw [mul_add,← mul_assoc, mul_comm (Real.exp (-H r)) A,mul_assoc,he,mul_one,
          ← intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral.integral_congr (fun t _ => hprod r t)
  intro r hr
  have hh := spectral_integral_gronwall a b A hab Y g hY hg hg0 hYbound r hr
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (H r)).le
  have he : Real.exp (H r)*Real.exp (-H r)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  change Real.exp (H r)*(Real.exp (-H r)*X r)≤ _ at hm
  rw [← mul_assoc,he,one_mul] at hm
  calc
    X r ≤ Real.exp (H r)*(A*Real.exp (∫ t in a..r, g t)) := hm
    _ = _ := by rw [← mul_assoc,mul_comm (Real.exp (H r)) A,mul_assoc,← Real.exp_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralActionError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The residual correction is small relative to the same action scale when
its scaled integral is small. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_action_convolution_bound
    (a r A : ℝ) (har : a≤ r) (hA : 0≤ A) (X g H : ℝ → ℝ)
    (hX : ContinuousOn X (Icc a r)) (hg : ContinuousOn g (Icc a r))
    (hH : ContinuousOn H (Icc a r)) (hg0 : ∀ t ∈ Icc a r, 0≤ g t)
    (hbound : ∀ t ∈ Icc a r, X t≤ A*Real.exp (H t+∫ s in a..t, g s)) :
    (∫ t in a..r, g t*Real.exp (H r-H t)*X t)≤
      A*Real.exp (H r+∫ s in a..r, g s)*(∫ t in a..r, g t) := by
  have hG (t : ℝ) (ht : t ∈ Icc a r) : (∫ s in a..t, g s)≤∫ s in a..r, g s := by
    have h1 : IntervalIntegrable g volume a t := ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hg.mono (Icc_subset_Icc le_rfl ht.2))
    have h2 : IntervalIntegrable g volume t r := ContinuousOn.intervalIntegrable_of_Icc ht.2
      (hg.mono (Icc_subset_Icc ht.1 le_rfl))
    have ha := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hn : 0≤∫ s in t..r, g s :=
      intervalIntegral.integral_nonneg ht.2 (fun s hs => hg0 s ⟨ht.1.trans hs.1,hs.2⟩)
    linarith
  have hleft : ContinuousOn (fun t => g t*Real.exp (H r-H t)*X t) (Icc a r) :=
    (hg.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))).mul hX
  have hright : ContinuousOn (fun t => (A*Real.exp (H r+∫ s in a..r, g s))*g t) (Icc a r) :=
    continuousOn_const.mul hg
  calc
    _ ≤ ∫ t in a..r, (A*Real.exp (H r+∫ s in a..r, g s))*g t := by
      apply intervalIntegral.integral_mono_on har
        (ContinuousOn.intervalIntegrable_of_Icc har hleft)
        (ContinuousOn.intervalIntegrable_of_Icc har hright)
      intro t ht
      calc
        _ ≤ g t*Real.exp (H r-H t)*(A*Real.exp (H t+∫ s in a..t, g s)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (mul_nonneg (hg0 t ht) (Real.exp_pos _).le)
        _ = g t*A*Real.exp (H r+∫ s in a..t, g s) := by
          have he : Real.exp (H r-H t)*Real.exp (H t+∫ s in a..t, g s)=
              Real.exp (H r+∫ s in a..t, g s) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            _ = g t*A*(Real.exp (H r-H t)*Real.exp (H t+∫ s in a..t, g s)) := by ring
            _ = _ := by rw [he]
        _ ≤ g t*A*Real.exp (H r+∫ s in a..r, g s) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl (hG t ht)))
            (mul_nonneg (hg0 t ht) hA)
        _ = _ := by ring
    _ = _ := intervalIntegral.integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar Dirichlet/outgoing Green formula used on the high-frequency shell.
The sign of its diagonal jump is recorded explicitly. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_hasDerivAt
    (D U : ℝ → ℂ × ℂ) (V : ℂ) (r : ℝ)
    (hD : HasDerivAt D (spectralScalarField V (D r)) r)
    (hU : HasDerivAt U (spectralScalarField V (U r)) r) :
    HasDerivAt (fun t => spectralScalarWronskian (D t) (U t)) 0 r := by
  have hD₁ : HasDerivAt (fun t => (D t).1) (D r).2 r :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hD₂ : HasDerivAt (fun t => (D t).2) (-V*(D r).1) r :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hU₁ : HasDerivAt (fun t => (U t).1) (U r).2 r :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hU₂ : HasDerivAt (fun t => (U t).2) (-V*(U r).1) r :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have h := (hD₁.mul hU₂).sub (hD₂.mul hU₁)
  apply h.congr_deriv
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scaled value/derivative norm in the fixed-shell transfer estimate.
Here `k` is the square root of the regularized frequency magnitude. -/

namespace DefocusingNLS

theorem spectralShellNorm_nonneg (k : ℝ) (hk : 0≤ k) (u : ℂ × ℂ) :
    0≤ spectralShellNorm k u := by
  exact add_nonneg (mul_nonneg hk (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hk) (norm_nonneg _))

theorem spectralShellNorm_smul (k : ℝ) (c : ℂ) (u : ℂ × ℂ) :
    spectralShellNorm k (c • u)=‖c‖*spectralShellNorm k u := by
  simp only [spectralShellNorm,Prod.smul_fst,Prod.smul_snd,norm_smul]
  ring

theorem spectralShellNorm_add_le (k : ℝ) (hk : 0≤ k) (u v : ℂ × ℂ) :
    spectralShellNorm k (u+v)≤ spectralShellNorm k u+spectralShellNorm k v := by
  dsimp only [spectralShellNorm,Prod.fst_add,Prod.snd_add]
  calc
    _ ≤ k*(‖u.1‖+‖v.1‖)+k⁻¹*(‖u.2‖+‖v.2‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk)
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hk))
    _ = _ := by ring

theorem spectralShellNorm_value (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    ‖u.1‖ ≤ spectralShellNorm k u/k := by
  apply (le_div_iff₀ hk).mpr
  dsimp only [spectralShellNorm]
  nlinarith [mul_nonneg (inv_nonneg.mpr hk.le) (norm_nonneg u.2)]

theorem spectralShellNorm_slope (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    ‖u.2‖ ≤ k*spectralShellNorm k u := by
  dsimp only [spectralShellNorm]
  have he : k*k⁻¹=1 := mul_inv_cancel₀ hk.ne'
  rw [mul_add,← mul_assoc k k⁻¹,he,one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem spectralShellNorm_zero (k : ℝ) : spectralShellNorm k 0=0 := by
  simp only [spectralShellNorm,Prod.fst_zero,Prod.snd_zero,norm_zero,mul_zero,add_zero]

theorem spectralShellNorm_eq_zero (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    spectralShellNorm k u=0 ↔ u=0 := by
  constructor
  · intro h
    have hf := spectralShellNorm_value k hk u
    have hg := spectralShellNorm_slope k hk u
    rw [h,zero_div] at hf
    rw [h,mul_zero] at hg
    exact Prod.ext (norm_eq_zero.mp (le_antisymm hf (norm_nonneg _)))
      (norm_eq_zero.mp (le_antisymm hg (norm_nonneg _)))
  · rintro rfl
    exact spectralShellNorm_zero k

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBranchCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A small weighted error around a graph branch controls both the value
and its Robin residual. -/

namespace DefocusingNLS

theorem spectralBranch_value_residual (k C A delta : ℝ) (hk : 0 < k) (hC : 0 ≤ C)
    (z L : ℂ) (D q : ℂ × ℂ) (hD : D.2 = L*D.1)
    (hA : k*‖D.1‖ = A) (hL : ‖L‖ ≤ C*k^2)
    (hclose : spectralShellNorm k (q-z • D) ≤ delta) :
    ‖z‖*A-delta ≤ k*‖q.1‖ ∧
      ‖q.2-L*q.1‖ ≤ (1+C)*k*delta := by
  let e := q-z • D
  have hd : 0 ≤ delta := (spectralShellNorm_nonneg k hk.le _).trans hclose
  have hval : ‖e.1‖ ≤ delta/k :=
    (spectralShellNorm_value k hk e).trans (div_le_div_of_nonneg_right hclose hk.le)
  have hder : ‖e.2‖ ≤ k*delta :=
    (spectralShellNorm_slope k hk e).trans (mul_le_mul_of_nonneg_left hclose hk.le)
  have hfirst : ‖z*D.1‖ ≤ ‖q.1‖+‖e.1‖ := by
    have he : z*D.1 = q.1-e.1 := by
      dsimp only [e,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
      ring
    rw [he]
    exact norm_sub_le _ _
  have hmult := mul_le_mul_of_nonneg_left hfirst hk.le
  have hscaled : k*‖z*D.1‖ = ‖z‖*A := by rw [norm_mul,← hA]; ring
  have hvalscaled : k*‖e.1‖ ≤ delta := by
    simpa only [mul_comm] using (le_div_iff₀ hk).mp hval
  refine ⟨by rw [hscaled] at hmult; nlinarith,?_⟩
  have he : q.2-L*q.1 = e.2-L*e.1 := by
    dsimp only [e,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [hD]
    ring
  rw [he]
  calc
    _ ≤ ‖e.2‖+‖L‖*‖e.1‖ := by simpa only [norm_mul] using norm_sub_le e.2 (L*e.1)
    _ ≤ k*delta+(C*k^2)*(delta/k) := by gcongr
    _ = (1+C)*k*delta := by field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCouplingEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two-channel perturbation has small Green norm when the scalar shell
frequencies are large. The coefficient decay is exactly the exterior r⁻² decay. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_inverse_square_integral (R E : ℝ) (hR : 0<R) (hRE : R≤ E) :
    (∫ t in R..E, (t^2)⁻¹)=R⁻¹-E⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc R E) :=
    continuousOn_id.inv₀ (fun t ht => ne_of_gt (hR.trans_le ht.1))
  have hi : IntervalIntegrable (fun t : ℝ => -(t^2)⁻¹) volume R E := by
    apply ContinuousOn.intervalIntegrable_of_Icc hRE
    exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ne_of_gt (hR.trans_le ht.1))) |>.neg
  have hd (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    convert! (hasDerivAt_id t).inv (ne_of_gt (hR.trans ht.1)) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [id_eq,neg_div,one_div]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRE hc hd hi
  rw [intervalIntegral.integral_neg] at he
  linarith

theorem spectral_inverse_square_integral_le (R E : ℝ) (hR : 0<R) (hRE : R≤ E) :
    (∫ t in R..E, (t^2)⁻¹)≤ R⁻¹ := by
  rw [spectral_inverse_square_integral R E hR hRE]
  exact sub_le_self _ (inv_nonneg.mpr (hR.trans_le hRE).le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreenRepresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mixed endpoint variation of constants. Every actual scalar solution is
recovered from its left outgoing coefficient, right Dirichlet coefficient,
and the Green integral, without a separate uniqueness assumption. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_forced
    (D U : ℝ → ℂ × ℂ) (V f g : ℂ) (r : ℝ)
    (hD : HasDerivAt D (spectralScalarField V (D r)+(0,f)) r)
    (hU : HasDerivAt U (spectralScalarField V (U r)+(0,g)) r) :
    HasDerivAt (fun t => spectralScalarWronskian (D t) (U t))
      ((D r).1*g-f*(U r).1) r := by
  have hD₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hD₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hU₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hU₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  apply ((hD₁.mul hU₂).sub (hD₂.mul hU₁)).congr_deriv
  dsimp only [spectralScalarField,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',Function.comp_apply,Prod.fst_add,Prod.snd_add]
  ring

theorem spectralScalarWronskian_decomposition (D U q : ℂ × ℂ) (W : ℂ)
    (hW : W≠0) (hdet : spectralScalarWronskian D U=W) :
    (spectralScalarWronskian q U/W) • D +
      (spectralScalarWronskian D q/W) • U=q := by
  have he : D.1*U.2-D.2*U.1=W := hdet
  apply Prod.ext
  · dsimp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,spectralScalarWronskian]
    field_simp
    linear_combination q.1*he
  · dsimp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,spectralScalarWronskian]
    field_simp
    linear_combination q.2*he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellGreenBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two action factors in the scalar Green kernel stay in their own channel.
No comparison between the actions of distinct channels is needed. -/

namespace DefocusingNLS

private theorem action_ratio (C c k H A B : ℝ)
    (hc : c≠0) (hk : k≠0) :
    (C*Real.exp A/k)/(c*Real.exp H)*(C*Real.exp (H-B))=
      C^2/(c*k)*Real.exp (A-B) := by
  have he : Real.exp A*Real.exp (H-B)=Real.exp H*Real.exp (A-B) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  field_simp
  linear_combination C^2*he

theorem spectralShellNorm_green_factor (kr kt C c HR Hr Ht : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c)
    (D U : ℂ × ℂ) (W : ℂ)
    (hD : spectralShellNorm kr D≤ C*Real.exp (HR-Hr))
    (hU : spectralShellNorm kt U≤ C*Real.exp Ht)
    (hW : c*Real.exp HR≤‖W‖) :
    spectralShellNorm kr ((U.1/W) • D)≤ C^2/(c*kt)*Real.exp (Ht-Hr) := by
  have hw : 0<‖W‖ := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hW
  have hD0 := spectralShellNorm_nonneg kr hkr D
  have hU0 := spectralShellNorm_nonneg kt hkt.le U
  have hv := spectralShellNorm_value kt hkt U
  rw [spectralShellNorm_smul,norm_div]
  calc
    _ ≤ (spectralShellNorm kt U/kt)/‖W‖*spectralShellNorm kr D := by
      gcongr
    _ ≤ (C*Real.exp Ht/kt)/(c*Real.exp HR)*(C*Real.exp (HR-Hr)) := by
      gcongr
    _ = _ := action_ratio C c kt HR Ht Hr hc.ne' hkt.ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTransferKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The initial-value transfer kernel of an approximate scalar frame.
Its exponential factor involves only the difference of the same channel's action. -/

namespace DefocusingNLS

theorem spectralShellNorm_neg (k : ℝ) (u : ℂ × ℂ) :
    spectralShellNorm k (-u)=spectralShellNorm k u := by
  simp only [spectralShellNorm,Prod.fst_neg,Prod.snd_neg,norm_neg]

theorem spectralShellNorm_sub_le (k : ℝ) (hk : 0≤ k) (u v : ℂ × ℂ) :
    spectralShellNorm k (u-v)≤ spectralShellNorm k u+spectralShellNorm k v := by
  simpa only [sub_eq_add_neg,spectralShellNorm_neg] using spectralShellNorm_add_le k hk u (-v)

theorem spectralScalarTransferKernel_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (kr kt C c Hr Ht r t : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c) (hW : c≤‖W‖)
    (hDr : spectralShellNorm kr (D r)≤ C*Real.exp Hr)
    (hDt : spectralShellNorm kt (D t)≤ C*Real.exp Ht)
    (hUr : spectralShellNorm kr (U r)≤ C*Real.exp (-Hr))
    (hUt : spectralShellNorm kt (U t)≤ C*Real.exp (-Ht)) :
    spectralShellNorm kr (spectralScalarTransferKernel D U W r t)≤
      (2*C^2/(c*kt))*Real.exp |Hr-Ht| := by
  have hW0 : c*Real.exp 0≤‖W‖ := by simpa only [Real.exp_zero,mul_one] using hW
  have hfirst := spectralShellNorm_green_factor kr kt C c 0 Hr Ht hkr hkt hC hc
    (U r) (D t) W (by simpa only [zero_sub] using hUr) hDt hW0
  have hsecond := spectralShellNorm_green_factor kr kt C c 0 (-Hr) (-Ht) hkr hkt hC hc
    (D r) (U t) W (by simpa only [zero_sub,neg_neg] using hDr) hUt hW0
  have hc0 : 0≤ C^2/(c*kt) := by positivity
  have h1 : Ht-Hr≤|Hr-Ht| := by simpa only [abs_sub_comm] using le_abs_self (Ht-Hr)
  have h2 : -Ht- -Hr≤|Hr-Ht| := by linarith [le_abs_self (Hr-Ht)]
  calc
    _ ≤ spectralShellNorm kr (((D t).1/W) • U r)+
        spectralShellNorm kr (((U t).1/W) • D r) := spectralShellNorm_sub_le kr hkr _ _
    _ ≤ C^2/(c*kt)*Real.exp (Ht-Hr)+C^2/(c*kt)*Real.exp (-Ht- -Hr) :=
      add_le_add hfirst hsecond
    _ ≤ C^2/(c*kt)*Real.exp |Hr-Ht|+C^2/(c*kt)*Real.exp |Hr-Ht| :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hc0)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hc0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integration in the scaled value/derivative norm on a finite interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellNorm_integral_le (a b k : ℝ) (hab : a≤ b) (hk : 0≤ k)
    (F : ℝ → ℂ × ℂ) (hF : ContinuousOn F (Icc a b)) :
    spectralShellNorm k (∫ t in a..b, F t)≤∫ t in a..b, spectralShellNorm k (F t) := by
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF
  have hif := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF.fst.norm
  have hig := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF.snd.norm
  have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  have hg := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  change (∫ t in a..b, (F t).1)=(∫ t in a..b, F t).1 at hf
  change (∫ t in a..b, (F t).2)=(∫ t in a..b, F t).2 at hg
  dsimp only [spectralShellNorm]
  rw [← hf,← hg,intervalIntegral.integral_add (hif.const_mul k) (hig.const_mul k⁻¹),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) hk)
    (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) (inv_nonneg.mpr hk))

theorem spectralShellNorm_integral_bound (a b k : ℝ) (hab : a≤ b) (hk : 0≤ k)
    (F : ℝ → ℂ × ℂ) (B : ℝ → ℝ)
    (hF : ContinuousOn F (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hbound : ∀ t ∈ Icc a b, spectralShellNorm k (F t)≤ B t) :
    spectralShellNorm k (∫ t in a..b, F t)≤∫ t in a..b, B t := by
  apply (spectralShellNorm_integral_le a b k hab hk F hF).trans
  have hN : ContinuousOn (fun t => spectralShellNorm k (F t)) (Icc a b) :=
    (continuousOn_const.mul hF.fst.norm).add (continuousOn_const.mul hF.snd.norm)
  exact intervalIntegral.integral_mono_on hab
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hN)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hB) hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Initial-value variation of constants on a closed shell. The frame and the
solution need differential equations only in the interior. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamel_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W≠0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r=(spectralScalarWronskian (q R) (U R)/W) • D r +
      (spectralScalarWronskian (D R) (q R)/W) • U r +
      spectralScalarDuhamelIntegral R D U W f r := by
  let A := fun t => spectralScalarWronskian (D t) (q t)/W
  let B := fun t => spectralScalarWronskian (q t) (U t)/W
  have hAc : ContinuousOn A (Icc R E) := by dsimp only [A,spectralScalarWronskian]; fun_prop
  have hBc : ContinuousOn B (Icc R E) := by dsimp only [B,spectralScalarWronskian]; fun_prop
  have hAD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt A ((D t).1*f t/W) t := by
    have hd : HasDerivAt D (spectralScalarField (V t) (D t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hD t ht
    simpa only [zero_mul,sub_zero] using
      (spectralScalarWronskian_forced D q (V t) 0 (f t) t hd (hq t ht)).div_const W
  have hBD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt B (-((U t).1*f t/W)) t := by
    have hu : HasDerivAt U (spectralScalarField (V t) (U t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hU t ht
    apply ((spectralScalarWronskian_forced q U (V t) (f t) 0 t (hq t ht) hu).div_const W).congr_deriv
    ring
  have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hiA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hAc.mono hs)
    (fun t ht => hAD t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 (((hDc.fst.mul hfc).div_const W).mono hs))
  have hiB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hBc.mono hs)
    (fun t ht => hBD t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 ((((hUc.fst.mul hfc).div_const W).neg).mono hs))
  rw [intervalIntegral.integral_neg] at hiB
  have ha : A r=A R+∫ t in R..r, (D t).1*f t/W := by linear_combination -hiA
  have hb : B r=B R-∫ t in R..r, (U t).1*f t/W := by linear_combination -hiB
  have he := spectralScalarWronskian_decomposition (D r) (U r) (q r) W hW (hdet r hr)
  change B r • D r+A r • U r=q r at he
  rw [ha,hb] at he
  rw [← he]
  dsimp only [A,B,spectralScalarDuhamelIntegral]
  module

theorem spectralScalarDuhamelIntegral_eq_integral
    (R r : ℝ) (hr : R≤ r) (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hf : ContinuousOn f (Icc R r)) :
    spectralScalarDuhamelIntegral R D U W f r=
      ∫ t in R..r, (f t) • spectralScalarTransferKernel D U W r t := by
  have hA : IntervalIntegrable (fun t => ((D t).1*f t/W) • U r) volume R r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (((hD.fst.mul hf).div_const W).smul continuousOn_const)
  have hB : IntervalIntegrable (fun t => ((U t).1*f t/W) • D r) volume R r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (((hU.fst.mul hf).div_const W).smul continuousOn_const)
  have he (t : ℝ) : (f t) • spectralScalarTransferKernel D U W r t=
      ((D t).1*f t/W) • U r-((U t).1*f t/W) • D r := by
    dsimp only [spectralScalarTransferKernel]
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hA hB,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDuhamelEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A weighted estimate for the actual Duhamel integral, with its same-channel
exponential factor retained for the subsequent Gronwall step. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamelIntegral_bound (R r kr : ℝ) (hr : R≤ r) (hk : 0≤ kr)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ) (B : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hf : ContinuousOn f (Icc R r)) (hB : ContinuousOn B (Icc R r))
    (hbound : ∀ t ∈ Icc R r, spectralShellNorm kr (spectralScalarTransferKernel D U W r t)≤ B t) :
    spectralShellNorm kr (spectralScalarDuhamelIntegral R D U W f r)≤
      ∫ t in R..r, B t*‖f t‖ := by
  rw [spectralScalarDuhamelIntegral_eq_integral R r hr D U W f hD hU hf]
  have hK : ContinuousOn (fun t => spectralScalarTransferKernel D U W r t) (Icc R r) :=
    ((hD.fst.div_const W).smul continuousOn_const).sub
      ((hU.fst.div_const W).smul continuousOn_const)
  apply spectralShellNorm_integral_bound R r kr hr hk _ _ (hf.smul hK) (hB.mul hf.norm)
  intro t ht
  change spectralShellNorm kr ((f t) • spectralScalarTransferKernel D U W r t)≤ B t*‖f t‖
  rw [spectralShellNorm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

theorem spectralScalarDuhamelIntegral_residual_bound
    (R r A : ℝ) (hr : R≤ r) (hA : 0≤ A)
    (D U q : ℝ → ℂ × ℂ) (W : ℂ) (e : ℝ → ℂ) (k H : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hq : ContinuousOn q (Icc R r)) (he : ContinuousOn e (Icc R r))
    (hk : ContinuousOn k (Icc R r)) (hH : ContinuousOn H (Icc R r))
    (hk0 : ∀ t ∈ Icc R r, 0<k t)
    (hbound : ∀ t ∈ Icc R r,
      spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
        A/k t*Real.exp (H r-H t)) :
    spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r)≤
      ∫ t in R..r, (A*‖e t‖/(k t)^2)*Real.exp (H r-H t)*spectralShellNorm (k t) (q t) := by
  have hkc : ContinuousOn (fun t => A/k t*Real.exp (H r-H t)) (Icc R r) :=
    (continuousOn_const.div hk (fun t ht => (hk0 t ht).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))
  have hb := spectralScalarDuhamelIntegral_bound R r (k r) hr (hk0 r ⟨hr,le_rfl⟩).le
    D U W (fun t => e t*(q t).1) _ hD hU (he.mul hq.fst) hkc hbound
  apply hb.trans
  have hN : ContinuousOn (fun t => spectralShellNorm (k t) (q t)) (Icc R r) :=
    (hk.mul hq.fst.norm).add (hk.inv₀ (fun t ht => (hk0 t ht).ne') |>.mul hq.snd.norm)
  have hright : ContinuousOn
      (fun t => (A*‖e t‖/(k t)^2)*Real.exp (H r-H t)*spectralShellNorm (k t) (q t)) (Icc R r) :=
    (((continuousOn_const.mul he.norm).div (hk.pow 2) (fun t ht => pow_ne_zero _ (hk0 t ht).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))).mul hN
  apply intervalIntegral.integral_mono_on hr
    (ContinuousOn.intervalIntegrable_of_Icc hr (hkc.mul (he.mul hq.fst).norm))
    (ContinuousOn.intervalIntegrable_of_Icc hr hright)
  intro t ht
  dsimp only [Pi.mul_apply]
  have hkt := hk0 t ht
  rw [norm_mul]
  calc
    _ ≤ (A/k t*Real.exp (H r-H t))*(‖e t‖*(spectralShellNorm (k t) (q t)/k t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (spectralShellNorm_value (k t) (hk0 t ht) (q t)) (norm_nonneg _)
    _ = _ := by field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDuhamelActionError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative error between a true solution and the propagated initial data
of an approximate frame. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamelIntegral_action_error
    (R r A C : ℝ) (hr : R ≤ r) (hA : 0≤A) (hC : 0≤C)
    (D U q : ℝ → ℂ × ℂ) (W : ℂ) (e : ℝ → ℂ) (k H : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hq : ContinuousOn q (Icc R r)) (he : ContinuousOn e (Icc R r))
    (hk : ContinuousOn k (Icc R r)) (hH : ContinuousOn H (Icc R r))
    (hk0 : ∀ t ∈ Icc R r, 0<k t)
    (hkernel : ∀ t ∈ Icc R r, spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
      A/k t*Real.exp (H r-H t))
    (hsolution : ∀ t ∈ Icc R r, spectralShellNorm (k t) (q t)≤
      C*Real.exp (H t+∫ s in R..t, A*‖e s‖/(k s)^2)) :
    spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r)≤
      C*Real.exp (H r+∫ s in R..r, A*‖e s‖/(k s)^2)*
        (∫ s in R..r, A*‖e s‖/(k s)^2) := by
  have hX : ContinuousOn (fun t => spectralShellNorm (k t) (q t)) (Icc R r) :=
    (hk.mul hq.fst.norm).add ((hk.inv₀ (fun t ht => (hk0 t ht).ne')).mul hq.snd.norm)
  have hg : ContinuousOn (fun t => A*‖e t‖/(k t)^2) (Icc R r) :=
    (continuousOn_const.mul he.norm).div (hk.pow 2) (fun t ht => pow_ne_zero _ (hk0 t ht).ne')
  exact (spectralScalarDuhamelIntegral_residual_bound R r A hr hA D U q W e k H
    hD hU hq he hk hH hk0 hkernel).trans
      (spectral_action_convolution_bound R r C hr hC _ _ H hX hg hH
        (fun t _ => by positivity) hsolution)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGrowingBranchCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A controlled residual and an exponentially smaller second branch leave
the actual Cauchy data in the growing branch's Robin cone. -/

namespace DefocusingNLS

theorem spectralGrowingBranch_error (k C H N eps : ℝ) (hk : 0 < k)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (a b : ℂ) (D U q : ℂ × ℂ)
    (hU : spectralShellNorm k U ≤ C*Real.exp (-H))
    (hb : ‖b‖ ≤ C/2*N)
    (herr : spectralShellNorm k (q-(a • D+b • U)) ≤ eps*Real.exp H*N) :
    spectralShellNorm k (q-a • D) ≤
      (eps+C^2/2*Real.exp (-2*H))*Real.exp H*N := by
  have heq : q-a • D = (q-(a • D+b • U))+b • U := by abel
  have hexp : Real.exp (-2*H)*Real.exp H = Real.exp (-H) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ spectralShellNorm k (q-(a • D+b • U))+spectralShellNorm k (b • U) := by
      rw [heq]
      exact spectralShellNorm_add_le k hk.le _ _
    _ ≤ eps*Real.exp H*N+(C/2*N)*(C*Real.exp (-H)) := by
      rw [spectralShellNorm_smul]
      exact add_le_add herr (mul_le_mul hb hU
        (spectralShellNorm_nonneg k hk.le _) (by positivity))
    _ = _ := by
      rw [add_mul,add_mul]
      have hh : C^2/2*Real.exp (-2*H)*Real.exp H*N = C^2/2*Real.exp (-H)*N := by
        rw [mul_assoc (C^2/2),hexp]
      rw [hh]
      ring

theorem spectralGrowingBranch_relative_cone (k H N theta : ℝ) (hk : 0 < k) (hN : 0 < N)
    (eps : ℝ) (heps : 0 < eps) (htheta : theta ≤ min (1/16) (eps/40)) (a L : ℂ) (D q : ℂ × ℂ)
    (hD : D.2 = L*D.1) (hvalue : k*‖D.1‖ = Real.exp H)
    (hL : ‖L‖ ≤ (3/2 : ℝ)*k^2) (ha : N/8 ≤ ‖a‖)
    (hclose : spectralShellNorm k (q-a • D) ≤ theta*Real.exp H*N) :
    q.1 ≠ 0 ∧ ‖q.2-L*q.1‖ ≤ eps*k^2*‖q.1‖ := by
  have hmass : 0 < Real.exp H*N := mul_pos (Real.exp_pos H) hN
  have htheta0 : 0 ≤ theta := by
    have hn := (spectralShellNorm_nonneg k hk.le _).trans hclose
    nlinarith
  obtain ⟨hv,hr⟩ := spectralBranch_value_residual k (3/2) (Real.exp H)
    (theta*Real.exp H*N) hk (by norm_num) a L D q hD hvalue hL hclose
  have ha' : (1/8 : ℝ)*(Real.exp H*N) ≤ ‖a‖*Real.exp H := by
    have hh := mul_le_mul_of_nonneg_right ha (Real.exp_pos H).le
    nlinarith
  have hval : (1/8-theta)*(Real.exp H*N) ≤ k*‖q.1‖ := by nlinarith
  have hsmall := (le_min_iff.mp htheta).1
  have hepssmall := (le_min_iff.mp htheta).2
  have hvalpos : 0 < k*‖q.1‖ := lt_of_lt_of_le (mul_pos (by linarith) hmass) hval
  refine ⟨norm_pos_iff.mp (by nlinarith),hr.trans ?_⟩
  have hc : (5/2 : ℝ)*theta ≤ eps*(1/8-theta) := by
    have hgap : (1/16 : ℝ) ≤ 1/8-theta := by linarith
    have hm := mul_le_mul_of_nonneg_left hgap heps.le
    linarith
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hk.le hmass.le)
  have hv' := mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ eps*k)
  nlinarith


theorem spectralGrowingBranch_value_lower (k H N theta : ℝ) (hk : 0 < k)
    (hN : 0 ≤ N) (htheta : theta ≤ 1/16) (a : ℂ) (D q : ℂ × ℂ)
    (hvalue : k*‖D.1‖ = Real.exp H) (ha : N/8 ≤ ‖a‖)
    (hclose : spectralShellNorm k (q-a • D) ≤ theta*Real.exp H*N) :
    (1/16 : ℝ)*Real.exp H*N ≤ k*‖q.1‖ := by
  let e := q-a • D
  have hsmall : k*‖e.1‖ ≤ theta*Real.exp H*N := by
    calc
      _ ≤ spectralShellNorm k e := le_add_of_nonneg_right (by
        exact mul_nonneg (inv_nonneg.mpr hk.le) (norm_nonneg _))
      _ ≤ _ := hclose
  have he : a*D.1 = q.1-e.1 := by
    dsimp only [e,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
    ring
  have htriangle := mul_le_mul_of_nonneg_left (norm_sub_le q.1 e.1) hk.le
  rw [← he,norm_mul] at htriangle
  have hlow := mul_le_mul_of_nonneg_right ha (Real.exp_pos H).le
  have hmass : 0 ≤ Real.exp H*N := mul_nonneg (Real.exp_pos H).le hN
  have hthetaN := mul_le_mul_of_nonneg_right htheta hmass
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPotentialResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The WKB residual written in terms of derivatives of the squared momentum.
These are exactly the two terms integrated away from a turning point. -/

namespace DefocusingNLS

theorem spectralWKB_potential_residual (p d e : ℂ) (hp : p≠0) :
    homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))=
      (5/16 : ℂ)*d^2/p^4-e/(4*p^2) := by
  dsimp only [homogeneousSpectralWKBResidual]
  field_simp [hp]
  ring

theorem spectralWKB_potential_residual_norm (p d e : ℂ) (hp : p≠0) :
    ‖homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))‖≤
      (5/16 : ℝ)*‖d‖^2/‖p‖^4+‖e‖/(4*‖p‖^2) := by
  rw [spectralWKB_potential_residual p d e hp]
  have hb := norm_sub_le ((5/16 : ℂ)*d^2/p^4) (e/(4*p^2))
  norm_num only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat] at hb
  exact hb

theorem spectralWKB_potential_residual_weighted (p d e : ℂ) (k : ℝ)
    (hk : 0<k) (hkp : k≤‖p‖) :
    ‖homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))‖/‖p‖≤
      (5/16 : ℝ)*‖d‖^2/k^5+‖e‖/(4*k^3) := by
  have hp0 : 0<‖p‖ := hk.trans_le hkp
  calc
    _ ≤ ((5/16 : ℝ)*‖d‖^2/‖p‖^4+‖e‖/(4*‖p‖^2))/‖p‖ :=
      div_le_div_of_nonneg_right (spectralWKB_potential_residual_norm p d e (norm_pos_iff.mp hp0)) hp0.le
    _ = (5/16 : ℝ)*‖d‖^2/‖p‖^5+‖e‖/(4*‖p‖^3) := by field_simp
    _ ≤ _ := by gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRoot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuously chosen square root on the positive-real-part region,
with its derivative in the rational form needed by the WKB residual. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_sq (z : ℂ) : (Complex.sqrt z)^2=z :=
  Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ)≠0)

theorem spectralComplexSqrt_ne_zero (z : ℂ) (hz : z≠0) : Complex.sqrt z≠0 := by
  intro he
  have hh := spectralComplexSqrt_sq z
  rw [he,zero_pow (by decide : 2≠0)] at hh
  exact hz hh.symm

theorem spectralComplexSqrt_hasDerivAt (Z : ℝ → ℂ) (d : ℂ) (r : ℝ)
    (hZ : HasDerivAt Z d r) (hRe : 0<(Z r).re) :
    HasDerivAt (fun t => Complex.sqrt (Z t)) (d/(2*Complex.sqrt (Z r))) r := by
  have hslit : Z r ∈ Complex.slitPlane := Or.inl hRe
  have hp := ((Complex.differentiableAt_sqrt hslit).restrictScalars ℝ).comp r hZ.differentiableAt
  have hpd := hp.hasDerivAt
  have hsq := hpd.pow 2
  have heq : (fun t => (Complex.sqrt (Z t))^2)=Z := funext (fun t => spectralComplexSqrt_sq (Z t))
  change HasDerivAt (fun t => (Complex.sqrt (Z t))^2) _ r at hsq
  rw [heq] at hsq
  have he := hsq.unique hZ
  have hz : Z r≠0 := by intro hz; rw [hz] at hRe; norm_num at hRe
  have hp0 := spectralComplexSqrt_ne_zero (Z r) hz
  apply hpd.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply] at he
  apply (eq_div_iff (mul_ne_zero (by norm_num) hp0)).mpr
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

theorem spectralComplexSqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖^2=‖z‖ := by
  simpa only [norm_pow] using congrArg norm (spectralComplexSqrt_sq z)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRootJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first two momentum derivatives used in the WKB residual. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_slope_hasDerivAt (Z d : ℝ → ℂ) (e : ℂ) (r : ℝ)
    (hZ : HasDerivAt Z (d r) r) (hd : HasDerivAt d e r) (hRe : 0<(Z r).re) :
    HasDerivAt (fun t => d t/(2*Complex.sqrt (Z t)))
      (e/(2*Complex.sqrt (Z r))-(d r)^2/(4*(Complex.sqrt (Z r))^3)) r := by
  have hp := spectralComplexSqrt_hasDerivAt Z (d r) r hZ hRe
  have hz : Z r≠0 := by intro he; rw [he] at hRe; norm_num at hRe
  have hp0 := spectralComplexSqrt_ne_zero (Z r) hz
  apply (hd.div (hp.const_mul 2) (mul_ne_zero (by norm_num) hp0)).congr_deriv
  field_simp [hp0]
  ring

theorem spectralWKBSquaredMomentum_re (sign F gamma : ℝ) :
    (spectralWKBSquaredMomentum sign F gamma).re=sign*F := by
  simp only [spectralWKBSquaredMomentum,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem spectralWKBSquaredMomentum_norm_lower (sign F gamma : ℝ)
    (hs : sign^2=1) : |F|≤‖spectralWKBSquaredMomentum sign F gamma‖ := by
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have he : |(spectralWKBSquaredMomentum sign F gamma).re|=|F| := by
    rw [spectralWKBSquaredMomentum_re,abs_mul,hsign,one_mul]
  rw [← he]
  exact Complex.abs_re_le_norm _

theorem spectralWKBSqrt_frequency_lower (sign F gamma : ℝ) (hs : sign^2=1) :
    Real.sqrt |F|≤‖Complex.sqrt (spectralWKBSquaredMomentum sign F gamma)‖ := by
  have hn := spectralWKBSquaredMomentum_norm_lower sign F gamma hs
  have hp := spectralComplexSqrt_norm_sq (spectralWKBSquaredMomentum sign F gamma)
  have hsq := Real.sq_sqrt (abs_nonneg F)
  nlinarith [Real.sqrt_nonneg |F|,norm_nonneg (Complex.sqrt (spectralWKBSquaredMomentum sign F gamma))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleFrequencyJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Momentum jets for the actual scalar Liouville frequency on either side of its turn. -/

namespace DefocusingNLS

theorem spectralLiouvilleSlope_hasDerivAt (eta r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralLiouvilleSlope eta) (spectralLiouvilleSecond eta r) r := by
  have hd := ((hasDerivAt_id r).div_const 8).add
    ((((hasDerivAt_id r).pow 3).inv (pow_ne_zero 3 hr.ne')).const_mul (2*(eta+99/4)))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp only [spectralLiouvilleSlope,Pi.add_apply,Pi.inv_apply,Pi.pow_apply,id_eq]
    ring
  · dsimp only [spectralLiouvilleSecond,Pi.pow_apply,id_eq]
    field_simp [hr.ne']
    ring

theorem spectralLiouvilleMomentum_hasDerivAt (sign h b eta omega gamma r : ℝ)
    (hr : 0 < r) (hpos : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    HasDerivAt (spectralLiouvilleMomentum sign h b eta omega gamma)
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma r)) r := by
  have hd := ((homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).ofReal_comp.add_const
    (Complex.I*(gamma : ℂ))).const_mul (sign : ℂ)
  exact spectralComplexSqrt_hasDerivAt _ _ r hd
    (by simpa only [spectralWKBSquaredMomentum_re] using hpos)

theorem spectralLiouvilleMomentumSlope_hasDerivAt (sign h b eta omega gamma r : ℝ)
    (hr : 0 < r) (hpos : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    HasDerivAt (fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma t))
      ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma r)-
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))^2/
        (4*(spectralLiouvilleMomentum sign h b eta omega gamma r)^3)) r := by
  have hd := ((homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).ofReal_comp.add_const
    (Complex.I*(gamma : ℂ))).const_mul (sign : ℂ)
  have he := (spectralLiouvilleSlope_hasDerivAt eta r hr).ofReal_comp.const_mul (sign : ℂ)
  exact spectralComplexSqrt_slope_hasDerivAt _ _ _ r hd he
    (by simpa only [spectralWKBSquaredMomentum_re] using hpos)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSqrtApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex momentum differs from the positive real momentum by at most
|gamma|/sqrt(x). This is the pointwise estimate behind the bounded action error. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_re_nonneg (z : ℂ) : 0≤(Complex.sqrt z).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleActionOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real forbidden action decreases toward its endpoint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_action_antitone (h b eta omega gamma R E : ℝ)
    (hR : 0 < R)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
    AntitoneOn (fun r => (∫ t in r..E, p t).re) (Icc R E) := by
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  have hpc : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt (-1) h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  change AntitoneOn (fun r => (∫ t in r..E, p t).re) (Icc R E)
  intro r hr s hs hrs
  have hi₁ : IntervalIntegrable p volume r s :=
    (hpc.mono (Icc_subset_Icc hr.1 hs.2)).intervalIntegrable_of_Icc hrs
  have hi₂ : IntervalIntegrable p volume s E :=
    (hpc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
  have he := congrArg Complex.re (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂)
  have hn : 0 ≤ (∫ t in r..s, p t).re := by
    have heRe : (∫ t in r..s, p t).re = ∫ t in r..s, (p t).re :=
      (intervalIntegral.intervalIntegral_re hi₁).symm
    rw [heRe]
    exact intervalIntegral.integral_nonneg hrs (fun t _ => spectralComplexSqrt_re_nonneg _)
  simp only [Complex.add_re] at he
  change (∫ t in s..E, p t).re ≤ (∫ t in r..E, p t).re
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact residual of the complex Liouville momentum is controlled by the
real frequency derivatives, on either side of a turning point. -/

namespace DefocusingNLS

theorem spectralLiouville_weighted_residual_le
    (sign h b eta omega gamma r : ℝ) (hs : sign^2=1)
    (hF : homogeneousSpectralLocalizationFrequency h b eta omega r≠0) :
    ‖spectralLiouvilleResidual sign h b eta omega gamma r‖/
        ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖≤
      (5/16 : ℝ)*(spectralLiouvilleSlope eta r)^2/
        (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|)^5+
      |spectralLiouvilleSecond eta r|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|)^3) := by
  have hk : 0<Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r| :=
    Real.sqrt_pos.2 (abs_pos.2 hF)
  have hsp : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have hh := spectralWKB_potential_residual_weighted
    (spectralLiouvilleMomentum sign h b eta omega gamma r)
    ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))
    ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ))
    (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|) hk
    (spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma hs)
  simpa only [spectralLiouvilleResidual,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    hsp,one_mul,sq_abs] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidualContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual complex WKB residual away from the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralLiouvilleResidual_continuousOn
    (sign h b eta omega gamma a c : ℝ) (hs : sign^2=1)
    (ha : 0<a) (hF : ∀ t ∈ Icc a c,
      0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ContinuousOn (spectralLiouvilleResidual sign h b eta omega gamma) (Icc a c) ∧
    ContinuousOn (fun t => ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖) (Icc a c) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let D := fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let E := fun t => (sign : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha.trans_le ht.1
  have hp : ContinuousOn p (Icc a c) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t (ht0 t ht)
      (hF t ht)).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have := hF t ht
      rw [he,mul_zero] at this
      exact lt_irrefl _ this
    have hk := spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    have hkn := Real.sqrt_pos.2 (abs_pos.2 hf)
    exact norm_pos_iff.mp (lt_of_lt_of_le hkn hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc a c) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hE : ContinuousOn E (Icc a c) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn he)
  have hres : ContinuousOn (spectralLiouvilleResidual sign h b eta omega gamma) (Icc a c) := by
    have hc : ContinuousOn (fun t => (5/16 : ℂ)*(D t)^2/(p t)^4-
        E t/(4*(p t)^2)) (Icc a c) :=
      ((continuousOn_const.mul (hD.pow 2)).div (hp.pow 4)
      (fun t ht => pow_ne_zero _ (hpn t ht))).sub
      (hE.div (continuousOn_const.mul (hp.pow 2))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
    apply hc.congr
    intro t ht
    exact spectralWKB_potential_residual (p t) (D t) (E t) (hpn t ht)
  exact ⟨hres,hres.norm.div hp.norm (fun t ht => norm_ne_zero_iff.mpr (hpn t ht))⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBWeightedPrimitives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two exact weighted primitives used in the outer WKB residual integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_integral_cube (a b : ℝ) (hab : a≤b) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, g t/(p t)^3)=2/p a-2/p b := by
  let A := fun t => (-2 : ℝ)*(p t)⁻¹
  have hAc : ContinuousOn A (Icc a b) := continuousOn_const.mul (hp.inv₀ (fun t ht => (hp0 t ht).ne'))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (g t/(p t)^3) t := by
    apply ((hD t ht).inv (hp0 t ⟨ht.1.le,ht.2.le⟩).ne' |>.const_mul (-2)).congr_deriv
    field_simp
  have hi : IntervalIntegrable (fun t => g t/(p t)^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 3) (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = -2*(p b)⁻¹-(-2*(p a)⁻¹) := he
    _ = _ := by ring

theorem spectralWKB_integral_fifth (a b : ℝ) (hab : a≤b) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, g t/(p t)^5)=2/(3*(p a)^3)-2/(3*(p b)^3) := by
  let A := fun t => (-2/3 : ℝ)*((p t)^3)⁻¹
  have hAc : ContinuousOn A (Icc a b) :=
    continuousOn_const.mul ((hp.pow 3).inv₀ (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (g t/(p t)^5) t := by
    apply (((hD t ht).pow 3).inv (pow_ne_zero _ (hp0 t ⟨ht.1.le,ht.2.le⟩).ne') |>.const_mul (-2/3)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [(hp0 t ⟨ht.1.le,ht.2.le⟩).ne']
    ring
  have hi : IntervalIntegrable (fun t => g t/(p t)^5) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 5) (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = (-2/3)*((p b)^3)⁻¹-((-2/3)*((p a)^3)⁻¹) := he
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBResidualIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated WKB error from exact momentum primitives. The constants only
use derivative bounds and the momentum at the near endpoint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_residual_integral (a b A B : ℝ) (hab : a≤b)
    (hA : 0≤A) (hB : 0≤B) (p g e : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ContinuousOn e (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hg0 : ∀ t ∈ Icc a b, 0≤g t) (hgB : ∀ t ∈ Icc a b, g t≤B)
    (heA : ∀ t ∈ Icc a b, |e t|≤A*g t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      5*B/(24*(p a)^3)+A/(2*p a) := by
  have hpn (t : ℝ) (ht : t ∈ Icc a b) : p t≠0 := (hp0 t ht).ne'
  have hi3 : IntervalIntegrable (fun t => g t/(p t)^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 3) (fun t ht => pow_ne_zero _ (hpn t ht)))
  have hi5 : IntervalIntegrable (fun t => g t/(p t)^5) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 5) (fun t ht => pow_ne_zero _ (hpn t ht)))
  have hif : IntervalIntegrable
      (fun t => (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
        (fun t ht => pow_ne_zero _ (hpn t ht))).add
        (he.abs.div (continuousOn_const.mul (hp.pow 3))
          (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht)))))
  have hbound : (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      (5*B/16)*(∫ t in a..b, g t/(p t)^5)+(A/4)*(∫ t in a..b, g t/(p t)^3) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi5.const_mul _) (hi3.const_mul _)]
    apply intervalIntegral.integral_mono_on hab hif
      ((hi5.const_mul _).add (hi3.const_mul _))
    intro t ht
    have hp5 : 0≤(p t)^5 := (pow_pos (hp0 t ht) _).le
    have hp3 : 0≤(p t)^3 := (pow_pos (hp0 t ht) _).le
    have hb : (g t)^2≤B*g t := by nlinarith [hg0 t ht,hgB t ht]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ)≤5/16)) hp5
    have h2 := div_le_div_of_nonneg_right (heA t ht)
      (mul_nonneg (by norm_num : (0 : ℝ)≤4) hp3)
    convert add_le_add h1 h2 using 1
    all_goals try with_reducible_and_instances rfl
    ring
  rw [spectralWKB_integral_fifth a b hab p g hp hg hp0 hD,
    spectralWKB_integral_cube a b hab p g hp hg hp0 hD] at hbound
  have hpa : 0<p a := hp0 a ⟨le_rfl,hab⟩
  have hpb : 0<p b := hp0 b ⟨hab,le_rfl⟩
  have h3 : 0≤2/(3*(p b)^3) := by positivity
  have h1 : 0≤2/p b := by positivity
  have hdrop3 := mul_nonneg (show 0≤5*B/16 by positivity) h3
  have hdrop1 := mul_nonneg (show 0≤A/4 by positivity) h1
  calc
    _ ≤ (5*B/16)*(2/(3*(p a)^3)-2/(3*(p b)^3))+(A/4)*(2/p a-2/p b) := hbound
    _ ≤ (5*B/16)*(2/(3*(p a)^3))+(A/4)*(2/p a) := by nlinarith
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleIntegralComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integral comparison for the actual complex residual on a fixed-sign interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_residual_integral_le
    (sign h b eta omega gamma a c : ℝ) (hs : sign^2=1) (ha : 0<a) (hac : a ≤ c)
    (hF : ∀ t ∈ Icc a c, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in a..c, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖)≤
    ∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^3) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha.trans_le ht.1
  have hFn (t : ℝ) (ht : t ∈ Icc a c) : F t≠0 := by
    intro he
    have hh := hF t ht
    change 0 < sign*F t at hh
    rw [he,mul_zero] at hh
    exact lt_irrefl _ hh
  have hFc : ContinuousOn F (Icc a c) := fun t ht =>
    (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ht0 t ht)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => Real.sqrt |F t|) (Icc a c) :=
    Real.continuous_sqrt.comp_continuousOn hFc.abs
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : Real.sqrt |F t|≠0 :=
    (Real.sqrt_pos.2 (abs_pos.2 (hFn t ht))).ne'
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hreal : ContinuousOn (fun t => (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt |F t|)^5+|spectralLiouvilleSecond eta t|/(4*(Real.sqrt |F t|)^3))
      (Icc a c) := ((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
      (fun t ht => pow_ne_zero _ (hpn t ht))).add
      (he.abs.div (continuousOn_const.mul (hp.pow 3))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hcomplex := (spectralLiouvilleResidual_continuousOn sign h b eta omega gamma a c hs ha hF).2
  exact intervalIntegral.integral_mono_on hac
    (hcomplex.intervalIntegrable_of_Icc hac) (hreal.intervalIntegrable_of_Icc hac)
    (fun t ht => spectralLiouville_weighted_residual_le sign h b eta omega gamma t hs (hFn t ht))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleNormPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positivity of the actual Liouville Cauchy-state weight away from a turn. -/

namespace DefocusingNLS

theorem spectralLiouville_norm_weight_pos (sign h b eta omega gamma r : ℝ)
    (hs : sign^2=1) (hF : homogeneousSpectralLocalizationFrequency h b eta omega r≠0) :
    0<Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖ := by
  apply Real.sqrt_pos.2
  exact (Real.sqrt_pos.2 (abs_pos.2 hF)).trans_le
    (spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit WKB frame with constant Wronskian, for the scalar transfer
on either side of the turning interval. -/

namespace DefocusingNLS

theorem spectralWKBValue_product (a S : ℂ) :
    spectralWKBValue a S*spectralWKBValue a (-S)=a^2 := by
  dsimp only [spectralWKBValue]
  calc
    _ = a^2*(Complex.exp S*Complex.exp (-S)) := by ring
    _ = a^2 := by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

theorem spectralWKBState_wronskian (chi p v a S : ℂ) (ha : p*a^2=1) :
    spectralScalarWronskian (spectralWKBState chi p v a S)
      (spectralWKBState (-chi) p v a (-S))= -2*chi := by
  have hp := spectralWKBValue_product a S
  calc
    _ = -2*chi*p*(spectralWKBValue a S*spectralWKBValue a (-S)) := by
      dsimp only [spectralScalarWronskian,spectralWKBState,homogeneousSpectralWKBLog]
      ring
    _ = -2*chi := by rw [hp]; linear_combination -2*chi*ha

theorem spectralWKBValue_hasDerivAt
    (chi : ℂ) (p v a S : ℝ → ℂ) (r : ℝ)
    (ha : HasDerivAt a (-(v r/(2*p r))*a r) r)
    (hS : HasDerivAt S (chi*p r) r) :
    HasDerivAt (fun t => spectralWKBValue (a t) (S t))
      (homogeneousSpectralWKBLog chi (p r) (v r)*spectralWKBValue (a r) (S r)) r := by
  apply (ha.mul hS.cexp).congr_deriv
  dsimp only [homogeneousSpectralWKBLog,spectralWKBValue]
  ring

theorem spectralWKBState_hasDerivAt
    (chi : ℂ) (p v a S : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r≠0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r)
    (ha : HasDerivAt a (-(v r/(2*p r))*a r) r)
    (hS : HasDerivAt S (chi*p r) r) :
    HasDerivAt (fun t => spectralWKBState chi (p t) (v t) (a t) (S t))
      ((spectralWKBState chi (p r) (v r) (a r) (S r)).2,
        (chi^2*(p r)^2+homogeneousSpectralWKBResidual (p r) (v r) w)*
          (spectralWKBState chi (p r) (v r) (a r) (S r)).1) r := by
  have hz := spectralWKBValue_hasDerivAt chi p v a S r ha hS
  exact hz.prodMk (homogeneousSpectralWKB_acceleration chi p v
    (fun t => spectralWKBValue (a t) (S t)) w r hp0 hp hv hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the WKB amplitude by an actual scalar integral. Its normalization
is propagated by differentiation; no choice of a logarithm branch is needed. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellPrimitive_hasDerivAt (R E : ℝ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc R E)) (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (fun s => ∫ t in R..s, f t) (f r) r := by
  have hi : IntervalIntegrable f volume R r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le))
  have hc : ContinuousAt f r := hf.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hm : StronglyMeasurableAtFilter f (nhds r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) r hr
  exact intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem spectralWKBAmplitude_initial (R : ℝ) (a₀ : ℂ) (p v : ℝ → ℂ) :
    spectralWKBAmplitude R a₀ p v R=a₀ := by
  simp only [spectralWKBAmplitude,intervalIntegral.integral_same,Complex.exp_zero,mul_one]

theorem spectralWKBAmplitude_continuousOn (R E : ℝ) (hRE : R≤ E)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0) :
    ContinuousOn (spectralWKBAmplitude R a₀ p v) (Icc R E) := by
  have hq : ContinuousOn (fun t => -(v t/(2*p t))) (Icc R E) :=
    (hv.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hp0 t ht))).neg
  have hi : IntervalIntegrable (fun t => -(v t/(2*p t))) volume R E :=
    ContinuousOn.intervalIntegrable_of_Icc hRE hq
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show R ∈ uIcc R E from left_mem_uIcc)
  rw [uIcc_of_le hRE] at hc
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hc)

theorem spectralWKBAmplitude_hasDerivAt (R E : ℝ)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (spectralWKBAmplitude R a₀ p v)
      (-(v r/(2*p r))*spectralWKBAmplitude R a₀ p v r) r := by
  have hq : ContinuousOn (fun t => -(v t/(2*p t))) (Icc R E) :=
    (hv.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hp0 t ht))).neg
  have hd := (spectralShellPrimitive_hasDerivAt R E _ hq r hr).cexp.const_mul a₀
  apply hd.congr_deriv
  dsimp only [spectralWKBAmplitude]
  ring

theorem spectralWKBAmplitude_normalization (R E : ℝ) (hRE : R≤ E)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r) (ha₀ : p R*a₀^2=1)
    (r : ℝ) (hr : r ∈ Icc R E) :
    p r*(spectralWKBAmplitude R a₀ p v r)^2=1 := by
  have hac := spectralWKBAmplitude_continuousOn R E hRE a₀ p v hp hv hp0
  have hprod : ContinuousOn (fun t => p t*(spectralWKBAmplitude R a₀ p v t)^2) (Icc R E) := hp.mul (hac.pow 2)
  have hd (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt (fun s => p s*(spectralWKBAmplitude R a₀ p v s)^2) 0 t := by
    apply ((hpD t ht).mul ((spectralWKBAmplitude_hasDerivAt R E a₀ p v hp hv hp0 t ht).pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [hp0 t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hprod.mono (Icc_subset_Icc le_rfl hr.2))
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (continuous_const.intervalIntegrable R r)
  rw [intervalIntegral.integral_zero,spectralWKBAmplitude_initial,ha₀] at hi
  exact sub_eq_zero.mp hi.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar WKB frame is constructed from integrals, including its
normalization. Its constant Wronskian and differential equation are derived. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKBInitialAmplitude_normalization (z : ℂ) (hz : z≠0) :
    z*(spectralWKBInitialAmplitude z)^2=1 := by
  have hs := spectralComplexSqrt_ne_zero z hz
  have he := spectralComplexSqrt_sq z
  dsimp only [spectralWKBInitialAmplitude]
  field_simp
  exact he.symm

theorem spectralWKBPhase_continuousOn (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) :
    ContinuousOn (spectralWKBPhase R chi p) (Icc R E) := by
  have hi : IntervalIntegrable p volume R E := ContinuousOn.intervalIntegrable_of_Icc hRE hp
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show R ∈ uIcc R E from left_mem_uIcc)
  rw [uIcc_of_le hRE] at hc
  exact continuousOn_const.mul hc

theorem spectralWKBPhase_hasDerivAt (R E : ℝ) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (spectralWKBPhase R chi p) (chi*p r) r :=
  (spectralShellPrimitive_hasDerivAt R E p hp r hr).const_mul chi

theorem spectralWKBFrame_continuousOn (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0) :
    ContinuousOn (spectralWKBFrame R chi p v) (Icc R E) := by
  have ha := spectralWKBAmplitude_continuousOn R E hRE
    (spectralWKBInitialAmplitude (p R)) p v hp hv hp0
  have hS := spectralWKBPhase_continuousOn R E hRE chi p hp
  have hL : ContinuousOn (fun r => homogeneousSpectralWKBLog chi (p r) (v r)) (Icc R E) :=
    (continuousOn_const.mul hp).sub (hv.div (continuousOn_const.mul hp)
      (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))
  have hz := ha.mul (Complex.continuous_exp.comp_continuousOn hS)
  exact hz.prodMk (hL.mul hz)

theorem spectralWKBFrame_wronskian (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (r : ℝ) (hr : r ∈ Icc R E) :
    spectralScalarWronskian (spectralWKBFrame R chi p v r)
      (spectralWKBFrame R (-chi) p v r)= -2*chi := by
  have ha := spectralWKBAmplitude_normalization R E hRE
    (spectralWKBInitialAmplitude (p R)) p v hp hv hp0 hpD
    (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr
  have hS : spectralWKBPhase R (-chi) p r= -spectralWKBPhase R chi p r := neg_mul _ _
  dsimp only [spectralWKBFrame]
  rw [hS]
  exact spectralWKBState_wronskian _ _ _ _ _ ha

theorem spectralWKBFrame_hasDerivAt (R E : ℝ) (chi : ℂ) (p v : ℝ → ℂ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ r ∈ Icc R E, p r≠0) (w : ℂ) (r : ℝ) (hr : r ∈ Ioo R E)
    (hpD : HasDerivAt p (v r) r) (hvD : HasDerivAt v w r) :
    HasDerivAt (spectralWKBFrame R chi p v)
      (spectralScalarField (-(chi^2*(p r)^2+homogeneousSpectralWKBResidual (p r) (v r) w))
        (spectralWKBFrame R chi p v r)) r := by
  have hd := spectralWKBState_hasDerivAt chi p v
    (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v)
    (spectralWKBPhase R chi p) w r (hp0 r ⟨hr.1.le,hr.2.le⟩)
    hpD hvD (spectralWKBAmplitude_hasDerivAt R E _ p v hp hv hp0 r hr)
    (spectralWKBPhase_hasDerivAt R E chi p hp r hr)
  apply hd.congr_deriv
  simp only [spectralScalarField,spectralWKBFrame,neg_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The action is monotone after choosing the orientation of the WKB pair.
For an oscillatory branch the choice depends only on the sign of gamma. -/

open Set
namespace DefocusingNLS

theorem spectralWKBPhase_monotone (R E : ℝ) (hRE : R≤E) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hpositive : ∀ r ∈ Ioo R E, 0≤(chi*p r).re) :
    MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E) := by
  have hc := Complex.continuous_re.comp_continuousOn
    (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hd (r : ℝ) (hr : r ∈ Ioo R E) :
      HasDerivAt (fun t => (spectralWKBPhase R chi p t).re) (chi*p r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (spectralWKBPhase_hasDerivAt R E chi p hp r hr)
  apply monotoneOn_of_deriv_nonneg (convex_Icc R E) hc
  · intro r hr
    exact (hd r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hri : r ∈ Ioo R E := by simpa only [interior_Icc] using hr
    change 0≤deriv (fun t => (spectralWKBPhase R chi p t).re) r
    rw [(hd r hri).deriv]
    exact hpositive r hri

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarInitialBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The homogeneous term in variation of constants is controlled in the same
weighted norm as the forcing kernel. -/

namespace DefocusingNLS

theorem spectralScalarWronskian_shell_bound (k : ℝ) (hk : 0<k) (u v : ℂ × ℂ) :
    ‖spectralScalarWronskian u v‖≤ spectralShellNorm k u*spectralShellNorm k v := by
  have he : spectralShellNorm k u*spectralShellNorm k v=
      k^2*‖u.1‖*‖v.1‖+‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖+
        k⁻¹^2*‖u.2‖*‖v.2‖ := by
    dsimp only [spectralShellNorm]
    field_simp
    ring
  have hb : ‖spectralScalarWronskian u v‖≤‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖ := by
    simpa only [spectralScalarWronskian,norm_mul] using norm_sub_le (u.1*v.2) (u.2*v.1)
  rw [he]
  have h₁ : 0≤k^2*‖u.1‖*‖v.1‖ := by positivity
  have h₂ : 0≤k⁻¹^2*‖u.2‖*‖v.2‖ := by positivity
  linarith

theorem spectralScalarInitialTerm_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (q : ℂ × ℂ)
    (kr kt C c Hr Ht r t : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c) (hW : c≤‖W‖)
    (hDr : spectralShellNorm kr (D r)≤ C*Real.exp Hr)
    (hDt : spectralShellNorm kt (D t)≤ C*Real.exp Ht)
    (hUr : spectralShellNorm kr (U r)≤ C*Real.exp (-Hr))
    (hUt : spectralShellNorm kt (U t)≤ C*Real.exp (-Ht)) :
    spectralShellNorm kr ((spectralScalarWronskian q (U t)/W) • D r+
      (spectralScalarWronskian (D t) q/W) • U r)≤
      (2*C^2/c)*Real.exp |Hr-Ht| * spectralShellNorm kt q := by
  have hW0 : 0<‖W‖ := hc.trans_le hW
  have hn := spectralShellNorm_nonneg kt hkt.le q
  have hd0 := spectralShellNorm_nonneg kr hkr (D r)
  have hu0 := spectralShellNorm_nonneg kr hkr (U r)
  have hU0 := spectralShellNorm_nonneg kt hkt.le (U t)
  have hD0 := spectralShellNorm_nonneg kt hkt.le (D t)
  have hexp1 : Hr-Ht≤|Hr-Ht| := le_abs_self _
  have hexp2 : Ht-Hr≤|Hr-Ht| := by simpa only [abs_sub_comm] using le_abs_self (Ht-Hr)
  have hfirst : (spectralShellNorm kt q*spectralShellNorm kt (U t))/‖W‖*
      spectralShellNorm kr (D r)≤ C^2/c*Real.exp (Hr-Ht)*spectralShellNorm kt q := by
    calc
      _ ≤ (spectralShellNorm kt q*(C*Real.exp (-Ht)))/c*(C*Real.exp Hr) := by gcongr
      _ = _ := by rw [Real.exp_sub,Real.exp_neg]; field_simp
  have hsecond : (spectralShellNorm kt (D t)*spectralShellNorm kt q)/‖W‖*
      spectralShellNorm kr (U r)≤ C^2/c*Real.exp (Ht-Hr)*spectralShellNorm kt q := by
    calc
      _ ≤ ((C*Real.exp Ht)*spectralShellNorm kt q)/c*(C*Real.exp (-Hr)) := by gcongr
      _ = _ := by rw [Real.exp_sub,Real.exp_neg]; field_simp
  calc
    _ ≤ spectralShellNorm kr ((spectralScalarWronskian q (U t)/W) • D r)+
        spectralShellNorm kr ((spectralScalarWronskian (D t) q/W) • U r) :=
      spectralShellNorm_add_le kr hkr _ _
    _ = ‖spectralScalarWronskian q (U t)‖/‖W‖*spectralShellNorm kr (D r)+
        ‖spectralScalarWronskian (D t) q‖/‖W‖*spectralShellNorm kr (U r) := by
      rw [spectralShellNorm_smul,spectralShellNorm_smul,norm_div,norm_div]
    _ ≤ (spectralShellNorm kt q*spectralShellNorm kt (U t))/‖W‖*spectralShellNorm kr (D r)+
        (spectralShellNorm kt (D t)*spectralShellNorm kt q)/‖W‖*spectralShellNorm kr (U r) := by
      gcongr
      · exact spectralScalarWronskian_shell_bound kt hkt _ _
      · exact spectralScalarWronskian_shell_bound kt hkt _ _
    _ ≤ C^2/c*Real.exp (Hr-Ht)*spectralShellNorm kt q+
        C^2/c*Real.exp (Ht-Hr)*spectralShellNorm kt q := add_le_add hfirst hsecond
    _ ≤ C^2/c*Real.exp |Hr-Ht| * spectralShellNorm kt q+
        C^2/c*Real.exp |Hr-Ht| * spectralShellNorm kt q := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPerturbedTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A true solution is bounded by an explicitly constructed approximate frame.
The loss is the exponential of the integral of its scaled residual. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_perturbed_transfer
    (R E C c : ℝ) (hRE : R≤ E) (hC : 0≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k H : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hec : ContinuousOn e (Icc R E))
    (hkc : ContinuousOn k (Icc R E)) (hHc : ContinuousOn H (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0<k t) (hH : MonotoneOn H (Icc R E))
    (hW : c≤‖W‖) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t)≤ C*Real.exp (H t))
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t)≤ C*Real.exp (-H t)) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r)≤
      (2*C^2/c)*spectralShellNorm (k R) (q R)*
        Real.exp (H r-H R+∫ t in R..r, (2*C^2/c)*‖e t‖/(k t)^2) := by
  let A := 2*C^2/c
  let X := fun r => spectralShellNorm (k r) (q r)
  let g := fun r => A*‖e r‖/(k r)^2
  have hA : 0≤ A := by dsimp only [A] <;> positivity
  have hX : ContinuousOn X (Icc R E) :=
    (hkc.mul hqc.fst.norm).add ((hkc.inv₀ (fun t ht => (hk t ht).ne')).mul hqc.snd.norm)
  have hg : ContinuousOn g (Icc R E) :=
    (continuousOn_const.mul hec.norm).div (hkc.pow 2) (fun t ht => pow_ne_zero _ (hk t ht).ne')
  have hg0 (t : ℝ) (ht : t ∈ Icc R E) : 0≤ g t := by dsimp only [g] <;> positivity
  have hW0 : W≠0 := norm_pos_iff.mp (hc.trans_le hW)
  have hRI : R ∈ Icc R E := ⟨le_rfl,hRE⟩
  have hbound (r : ℝ) (hr : r ∈ Icc R E) :
      X r≤ (A*X R)*Real.exp (H r-H R)+
        ∫ t in R..r, g t*Real.exp ((H r-H R)-(H t-H R))*X t := by
    have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
    have hi := spectralScalarInitialTerm_bound D U W (q R)
      (k r) (k R) C c (H r) (H R) r R (hk r hr).le (hk R hRI) hC hc hW
      (hDb r hr) (hDb R hRI) (hUb r hr) (hUb R hRI)
    rw [abs_of_nonneg (sub_nonneg.mpr (hH hRI hr hr.1))] at hi
    have hker (t : ℝ) (ht : t ∈ Icc R r) :
        spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
          A/k t*Real.exp (H r-H t) := by
      have hh := spectralScalarTransferKernel_bound D U W (k r) (k t) C c (H r) (H t)
        r t (hk r hr).le (hk t (hs ht)) hC hc hW
        (hDb r hr) (hDb t (hs ht)) (hUb r hr) (hUb t (hs ht))
      rw [abs_of_nonneg (sub_nonneg.mpr (hH (hs ht) hr ht.2))] at hh
      convert hh using 1
      all_goals try with_reducible_and_instances rfl
      dsimp only [A]
      ring
    have hd := spectralScalarDuhamelIntegral_residual_bound R r A hr.1 hA D U q W e k H
      (hDc.mono hs) (hUc.mono hs) (hqc.mono hs) (hec.mono hs)
      (hkc.mono hs) (hHc.mono hs) (fun t ht => hk t (hs ht)) hker
    have heq := spectralScalarDuhamel_representation R E D U q V
      (fun t => e t*(q t).1) W hDc hUc hqc (hec.mul hqc.fst) hW0 hdet hD hU hq r hr
    calc
      X r ≤ spectralShellNorm (k r)
          ((spectralScalarWronskian (q R) (U R)/W) • D r+
            (spectralScalarWronskian (D R) (q R)/W) • U r)+
          spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r) := by
        change spectralShellNorm (k r) (q r)≤ _
        rw [heq]
        exact spectralShellNorm_add_le (k r) (hk r hr).le _ _
      _ ≤ _ := by
        have hdelta (t : ℝ) : (H r-H R)-(H t-H R)=H r-H t := by ring
        simpa only [A,g,X,hdelta,mul_assoc,mul_left_comm,mul_comm] using add_le_add hi hd
  exact spectral_action_gronwall R E (A*X R) hRE X g (fun r => H r-H R)
    hX hg (hHc.sub continuousOn_const) hg0 hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrameBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized WKB frame is uniformly bounded in the scalar transfer norm. -/

namespace DefocusingNLS

theorem spectralWKB_amplitude_norm (p a : ℂ) (k : ℝ) (hk : 0<k)
    (hkp : k^2=‖p‖) (ha : p*a^2=1) : k*‖a‖=1 := by
  have hn : ‖p‖*‖a‖^2=1 := by
    have he := congrArg norm ha
    simpa only [norm_mul,norm_pow,norm_one] using he
  have he : (k*‖a‖)^2=1 := by rw [mul_pow,hkp,hn]
  nlinarith [mul_nonneg hk.le (norm_nonneg a)]

theorem spectralWKB_log_bound (chi p v : ℂ) (hp : p≠0)
    (hchi : ‖chi‖≤ 1) (hv : ‖v‖≤‖p‖^2) :
    ‖homogeneousSpectralWKBLog chi p v‖≤(3/2 : ℝ)*‖p‖ := by
  have hp0 : 0<‖p‖ := norm_pos_iff.mpr hp
  calc
    _ ≤ ‖chi*p‖+‖v/(2*p)‖ := norm_sub_le _ _
    _ = ‖chi‖*‖p‖+‖v‖/(2*‖p‖) := by rw [norm_mul,norm_div,norm_mul]; norm_num
    _ ≤ 1*‖p‖+‖p‖^2/(2*‖p‖) := by gcongr
    _ = _ := by field_simp <;> ring

theorem spectralWKBState_shell_bound (chi p v a S : ℂ) (k : ℝ)
    (hk : 0<k) (hkp : k^2=‖p‖) (ha : p*a^2=1)
    (hchi : ‖chi‖≤ 1) (hv : ‖v‖≤‖p‖^2) :
    spectralShellNorm k (spectralWKBState chi p v a S)≤(5/2 : ℝ)*Real.exp S.re := by
  have hp0 : 0<‖p‖ := by rw [← hkp]; positivity
  have hka := spectralWKB_amplitude_norm p a k hk hkp ha
  have hL := spectralWKB_log_bound chi p v (norm_pos_iff.mp hp0) hchi hv
  have hder : k⁻¹*‖homogeneousSpectralWKBLog chi p v‖*‖a‖≤ 3/2 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hk.le)) (norm_nonneg a)).trans
    rw [← hkp]
    have he : k⁻¹*((3/2 : ℝ)*k^2)*‖a‖=(3/2 : ℝ)*(k*‖a‖) := by field_simp
    rw [he,hka,mul_one]
  dsimp only [spectralShellNorm,spectralWKBState,spectralWKBValue]
  rw [norm_mul,Complex.norm_exp,norm_mul,norm_mul,Complex.norm_exp]
  calc
    _ = (k*‖a‖+k⁻¹*‖homogeneousSpectralWKBLog chi p v‖*‖a‖)*Real.exp S.re := by ring
    _ ≤ (1+3/2)*Real.exp S.re := mul_le_mul_of_nonneg_right
      (by rw [hka]; linarith) (Real.exp_pos _).le
    _ = _ := by norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer for an actual scalar equation from the explicitly constructed WKB
frame. All frame equations and its nonzero Wronskian are discharged here. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_actual_transfer
    (R E : ℝ) (hRE : R≤ E) (chi : ℂ) (hchi : ‖chi‖=1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0<k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2=‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖≤‖p r‖^2)
    (hH : MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E))
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (-chi^2*(p r)^2) (q r)) r) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r)≤
      (25/4 : ℝ)*spectralShellNorm (k R) (q R)*
        Real.exp ((spectralWKBPhase R chi p r).re-(spectralWKBPhase R chi p R).re+
          ∫ t in R..r, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2) := by
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r≠0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  let e := fun r => -homogeneousSpectralWKBResidual (p r) (v r) (w r)
  let V := fun r => -(chi^2*(p r)^2-e r)
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let H := fun r => (spectralWKBPhase R chi p r).re
  have he : ContinuousOn e (Icc R E) := by
    exact ((continuousOn_const.mul ((hv.div hp hp0).pow 2)).sub
      (hw.div (continuousOn_const.mul hp)
        (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))).neg
  have hDc := spectralWKBFrame_continuousOn R E hRE chi p v hp hv hp0
  have hUc := spectralWKBFrame_continuousOn R E hRE (-chi) p v hp hv hp0
  have hHc : ContinuousOn H (Icc R E) :=
    Complex.continuous_re.comp_continuousOn (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt D (spectralScalarField (V t) (D t)) t := by
    simpa only [V,e,sub_neg_eq_add] using
      spectralWKBFrame_hasDerivAt R E chi p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
  have hU (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt U (spectralScalarField (V t) (U t)) t := by
    have hh := spectralWKBFrame_hasDerivAt R E (-chi) p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
    simpa only [V,e,sub_neg_eq_add,neg_sq] using hh
  have hODE' (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t := by
    apply (hODE t ht).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add,V]
      ring
  have hnorm : ‖(-2 : ℂ)*chi‖=2 := by rw [norm_mul,hchi,mul_one]; norm_num
  have hDb (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (D t)≤(5/2 : ℝ)*Real.exp (H t) := by
    exact spectralWKBState_shell_bound chi (p t) (v t) _ _ (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      hchi.le (hsmall t ht)
  have hUb (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp (-H t) := by
    have hh := spectralWKBState_shell_bound (-chi) (p t) (v t)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v t)
      (spectralWKBPhase R (-chi) p t) (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      (by simpa only [norm_neg] using hchi.le) (hsmall t ht)
    have hsre : (spectralWKBPhase R (-chi) p t).re= -H t := by
      dsimp only [spectralWKBPhase,H]
      rw [neg_mul,Complex.neg_re]
    change spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp ((spectralWKBPhase R (-chi) p t).re) at hh
    rw [hsre] at hh
    exact hh
  have ht := spectral_perturbed_transfer R E (5/2) 2 hRE (by norm_num) (by norm_num)
    D U q V e ((-2 : ℂ)*chi) k H hDc hUc hq he hk hHc hk0 hH
    (by rw [hnorm])
    (spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD) hD hU hODE' hDb hUb
  simpa only [e,norm_neg,show (2 : ℝ)*(5/2)^2/2=25/4 by norm_num] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFiniteExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence of the scalar comparison solutions on every compact interval,
using the weighted Picard construction. -/

open Set
namespace DefocusingNLS

theorem spectralScalarField_lipschitz (V : ℂ) (u v : ℂ × ℂ) :
    ‖spectralScalarField V u-spectralScalarField V v‖≤(1+‖V‖)*‖u-v‖ := by
  have hfst : ‖u.1-v.1‖≤‖u-v‖ := norm_fst_le (u-v)
  have hsnd : ‖u.2-v.2‖≤‖u-v‖ := norm_snd_le (u-v)
  have he : -V*u.1- -V*v.1= -V*(u.1-v.1) := by ring
  change max ‖u.2-v.2‖ ‖-V*u.1- -V*v.1‖≤_
  rw [he,norm_mul,norm_neg]
  apply max_le
  · nlinarith [mul_nonneg (norm_nonneg V) (norm_nonneg (u-v))]
  · have hh := mul_le_mul_of_nonneg_left hfst (norm_nonneg V)
    nlinarith [norm_nonneg (u-v)]

theorem spectralScalar_finite_exists (a b B : ℝ) (hab : a≤b) (hB : 0≤B)
    (V : ℝ → ℂ) (hV : Continuous V) (hbound : ∀ r ∈ Icc a b, ‖V r‖≤B)
    (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q a=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  have hT : 0≤b-a := sub_nonneg.mpr hab
  have hF (t : Icc (0 : ℝ) (b-a)) (u v : ℂ × ℂ) :
      ‖spectralScalarFiniteField a (b-a) V hV (t,u)-spectralScalarFiniteField a (b-a) V hV (t,v)‖≤
        (1+B)*‖u-v‖ := by
    apply (spectralScalarField_lipschitz (V (a+t)) u v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ht : a+(t : ℝ) ∈ Icc a b := by constructor <;> linarith [t.2.1,t.2.2]
    linarith [hbound _ ht]
  obtain ⟨z,hz,hz0,hzd⟩ := exists_radial_finite_solution (b-a) hT
    (spectralScalarFiniteField a (b-a) V hV) (1+B) (by positivity) hF x
  refine ⟨fun r => z (r-a),hz.comp (continuous_id.sub continuous_const),?_,?_⟩
  · simpa only [sub_self] using hz0
  · intro r hr
    have ht : r-a ∈ Icc (0 : ℝ) (b-a) := by constructor <;> linarith [hr.1,hr.2]
    have hd := (hzd (r-a) ht).scomp r ((hasDerivAt_id r).sub_const a)
    simp only [Function.comp_def,one_smul,id_eq] at hd
    change HasDerivAt (fun t => z (t-a)) (spectralScalarField (V (a+(r-a))) (z (r-a))) r at hd
    simpa only [show a+(r-a)=r by ring] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarLocalExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Scalar comparison solutions need only local coefficient continuity on the
interval under consideration. The coefficient is extended by clamping. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_local_exists (a b : ℝ) (hab : a≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q a=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  let W := fun r : ℝ => V (projIcc a b hab r)
  have hW : Continuous W := hV.domRestrict.comp continuous_projIcc
  have hWeq (r : ℝ) (hr : r ∈ Icc a b) : W r=V r := by
    simp only [W,projIcc_of_mem _ hr]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hbound (r : ℝ) (hr : r ∈ Icc a b) : ‖W r‖≤ max B 0 := by
    rw [hWeq r hr]
    exact (hB r hr).trans (le_max_left _ _)
  obtain ⟨q,hq,hqa,hqd⟩ := spectralScalar_finite_exists a b (max B 0) hab
    (le_max_right _ _) W hW hbound x
  refine ⟨q,hq,hqa,?_⟩
  intro r hr
  simpa only [hWeq r hr] using hqd r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflection of scalar Cauchy states and construction from terminal data. -/

open Set
namespace DefocusingNLS

theorem spectralScalarReflect_hasDerivAt (a b r : ℝ) (q : ℝ → ℂ × ℂ) (V : ℂ)
    (hq : HasDerivAt q (spectralScalarField V (q (a+b-r))) (a+b-r)) :
    HasDerivAt (spectralScalarReflect a b q)
      (spectralScalarField V (spectralScalarReflect a b q r)) r := by
  have hd := hq.scomp r ((hasDerivAt_id r).const_sub (a+b))
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  have hh := h1.prodMk h2.neg
  apply hh.congr_deriv
  apply Prod.ext
  · change (((-1 : ℝ) • spectralScalarField V (q (a+b-r))).1)=-(q (a+b-r)).2
    simp [spectralScalarField]
  · change -(((-1 : ℝ) • spectralScalarField V (q (a+b-r))).2)=-V*(q (a+b-r)).1
    simp [spectralScalarField]

theorem spectralScalarReflect_norm (a b r k : ℝ) (q : ℝ → ℂ × ℂ) :
    spectralShellNorm k (spectralScalarReflect a b q r)=spectralShellNorm k (q (a+b-r)) := by
  simp only [spectralScalarReflect,spectralShellNorm,norm_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBInitialError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Error of the actual solution relative to its propagated initial WKB
coefficients, measured on the same growing action scale. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_initial_action_error
    (R E : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hH : MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E))
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (-chi^2*(p r)^2) (q r)) r) :
    let D := spectralWKBFrame R chi p v
    let U := spectralWKBFrame R (-chi) p v
    let W := (-2 : ℂ)*chi
    let J := ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2
    spectralShellNorm (k E)
      (q E-((spectralScalarWronskian (q R) (U R)/W) • D E+
        (spectralScalarWronskian (D R) (q R)/W) • U E)) ≤
      ((25/4 : ℝ)*spectralShellNorm (k R) (q R))*
        Real.exp ((spectralWKBPhase R chi p E).re+J)*J := by
  dsimp only
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r≠0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  let e := fun r => -homogeneousSpectralWKBResidual (p r) (v r) (w r)
  let V := fun r => -(chi^2*(p r)^2-e r)
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let H := fun r => (spectralWKBPhase R chi p r).re
  have he : ContinuousOn e (Icc R E) := by
    exact ((continuousOn_const.mul ((hv.div hp hp0).pow 2)).sub
      (hw.div (continuousOn_const.mul hp)
        (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))).neg
  have hDc := spectralWKBFrame_continuousOn R E hRE chi p v hp hv hp0
  have hUc := spectralWKBFrame_continuousOn R E hRE (-chi) p v hp hv hp0
  have hD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt D (spectralScalarField (V t) (D t)) t := by
    simpa only [V,e,sub_neg_eq_add] using
      spectralWKBFrame_hasDerivAt R E chi p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
  have hU (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt U (spectralScalarField (V t) (U t)) t := by
    have hh := spectralWKBFrame_hasDerivAt R E (-chi) p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
    simpa only [V,e,sub_neg_eq_add,neg_sq] using hh
  have hODE' (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t := by
    apply (hODE t ht).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add,V]
      ring
  have hnorm : ‖(-2 : ℂ)*chi‖=2 := by rw [norm_mul,hchi,mul_one]; norm_num
  have hDb0 (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (D t)≤(5/2 : ℝ)*Real.exp (H t) := by
    exact spectralWKBState_shell_bound chi (p t) (v t) _ _ (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      hchi.le (hsmall t ht)
  have hUb0 (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp (-H t) := by
    have hh := spectralWKBState_shell_bound (-chi) (p t) (v t)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v t)
      (spectralWKBPhase R (-chi) p t) (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      (by simpa only [norm_neg] using hchi.le) (hsmall t ht)
    have hsre : (spectralWKBPhase R (-chi) p t).re= -H t := by
      dsimp only [spectralWKBPhase,H]
      rw [neg_mul,Complex.neg_re]
    change spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp ((spectralWKBPhase R (-chi) p t).re) at hh
    rw [hsre] at hh
    exact hh
  have hHc : ContinuousOn H (Icc R E) :=
    Complex.continuous_re.comp_continuousOn (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hzero : H R = 0 := by
    simp only [H,spectralWKBPhase,intervalIntegral.integral_same,mul_zero,Complex.zero_re]
  have ht := spectralWKB_actual_transfer R E hRE chi hchi p v w q k
    hp hv hw hq hk hk0 hkp hpD hvD hsmall hH hODE
  have hsol (t : ℝ) (htt : t ∈ Icc R E) : spectralShellNorm (k t) (q t) ≤
      ((25/4 : ℝ)*spectralShellNorm (k R) (q R))*
        Real.exp (H t+∫ s in R..t, (25/4 : ℝ)*‖e s‖/(k s)^2) := by
    have htt' := ht t htt
    change spectralShellNorm (k t) (q t) ≤
      ((25/4 : ℝ)*spectralShellNorm (k R) (q R))*
        Real.exp (H t-H R+∫ s in R..t,
          (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p s) (v s) (w s)‖/(k s)^2) at htt'
    rw [hzero,sub_zero] at htt'
    simpa only [e,norm_neg] using htt'
  have hker (t : ℝ) (htt : t ∈ Icc R E) :
      spectralShellNorm (k E) (spectralScalarTransferKernel D U ((-2 : ℂ)*chi) E t) ≤
        (25/4 : ℝ)/k t*Real.exp (H E-H t) := by
    have hh := spectralScalarTransferKernel_bound D U ((-2 : ℂ)*chi)
      (k E) (k t) (5/2) 2 (H E) (H t) E t (hk0 E ⟨hRE,le_rfl⟩).le
      (hk0 t htt) (by norm_num) (by norm_num) (by rw [hnorm])
      (hDb0 E ⟨hRE,le_rfl⟩) (hDb0 t htt) (hUb0 E ⟨hRE,le_rfl⟩) (hUb0 t htt)
    rw [abs_of_nonneg (sub_nonneg.mpr (hH htt ⟨hRE,le_rfl⟩ htt.2))] at hh
    convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (dsimp only [H] <;> ring)
  have herr := spectralScalarDuhamelIntegral_action_error R E (25/4)
    ((25/4 : ℝ)*spectralShellNorm (k R) (q R)) hRE (by norm_num)
    (mul_nonneg (by norm_num) (spectralShellNorm_nonneg _ (hk0 R ⟨le_rfl,hRE⟩).le _))
    D U q ((-2 : ℂ)*chi) e k H hDc hUc hq he hk hHc hk0 hker hsol
  have hrep := spectralScalarDuhamel_representation R E D U q V (fun t => e t*(q t).1)
    ((-2 : ℂ)*chi) hDc hUc hq (he.mul hq.fst)
    (norm_pos_iff.mp (by rw [hnorm]; norm_num))
    (spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD) hD hU hODE' E ⟨hRE,le_rfl⟩
  have heq : q E-((spectralScalarWronskian (q R) (U R)/((-2 : ℂ)*chi)) • D E+
      (spectralScalarWronskian (D R) (q R)/((-2 : ℂ)*chi)) • U E) =
      spectralScalarDuhamelIntegral R D U ((-2 : ℂ)*chi) (fun t => e t*(q t).1) E := by
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hrep)
  rw [heq]
  simpa only [e,norm_neg,H] using herr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBReflectedError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Propagate the growing WKB coefficient from the turning edge toward a
fixed inner radius by reflecting the actual Cauchy equation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_reflected_residual_integral (R E : ℝ)
    (p v w : ℝ → ℂ) (k : ℝ → ℝ) :
    (∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual
      (p (R+E-t)) (-v (R+E-t)) (w (R+E-t))‖/(k (R+E-t))^2) =
    ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2 := by
  simpa only [homogeneousSpectralWKBResidual,neg_div,neg_sq,
    add_sub_cancel_left,add_sub_cancel_right] using
    intervalIntegral.integral_comp_sub_left
      (fun t => (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2)
      (a := R) (b := E) (R+E)

theorem spectralWKB_reflected_phase (R E : ℝ) (p : ℝ → ℂ) :
    spectralWKBPhase R 1 (fun t => p (R+E-t)) E = ∫ t in R..E, p t := by
  simp only [spectralWKBPhase,one_mul]
  rw [intervalIntegral.integral_comp_sub_left]
  simp only [add_sub_cancel_left,add_sub_cancel_right]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFluxMargin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The selected oscillatory WKB branch has flux of the outgoing sign.
The derivative smallness already used for transfer supplies a fixed margin. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_re_two_thirds (F gamma : ℝ) (hF : 0 < F) :
    (2/3 : ℝ)*‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖ ≤
      (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))).re := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hr : 0 ≤ p.re := spectralComplexSqrt_re_nonneg _
  have he := congrArg Complex.re (spectralComplexSqrt_sq ((F : ℂ)+Complex.I*(gamma : ℂ)))
  change (p^2).re = ((F : ℂ)+Complex.I*(gamma : ℂ)).re at he
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_self,add_zero] at he
  have hn : ‖p‖^2 = p.re^2+p.im^2 := by
    simpa only [Complex.normSq_apply,pow_two] using Complex.sq_norm p
  apply (sq_le_sq₀ (by positivity : 0 ≤ (2/3 : ℝ)*‖p‖) hr).mp
  nlinarith [sq_nonneg p.re,sq_nonneg p.im]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBStateFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing WKB logarithmic slope gives a lower bound for the flux of
the full Cauchy state, measured by its scaled first coordinate. -/

namespace DefocusingNLS

theorem spectralWKBState_value_norm (chi p v a S : ℂ) (k : ℝ)
    (hk : 0 < k) (hkp : k^2 = ‖p‖) (ha : p*a^2 = 1) :
    k*‖(spectralWKBState chi p v a S).1‖ = Real.exp S.re := by
  have hka := spectralWKB_amplitude_norm p a k hk hkp ha
  simp only [spectralWKBState,spectralWKBValue,norm_mul,Complex.norm_exp]
  rw [← mul_assoc,hka,one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrameValue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact first-coordinate normalization of the constructed WKB frame and
the positive outgoing flux at its reference point. -/

open Set
namespace DefocusingNLS

theorem spectralWKBFrame_value_norm (R E : ℝ) (hRE : R ≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ t ∈ Icc R E, p t ≠ 0)
    (hpD : ∀ t ∈ Ioo R E, HasDerivAt p (v t) t)
    (k r : ℝ) (hk : 0 < k) (hkp : k^2 = ‖p r‖) (hr : r ∈ Icc R E) :
    k*‖(spectralWKBFrame R chi p v r).1‖ = Real.exp (spectralWKBPhase R chi p r).re := by
  exact spectralWKBState_value_norm chi (p r) (v r) _ _ k hk hkp
    (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
      (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr)

theorem spectralWKBFrame_initial (R : ℝ) (chi : ℂ) (p v : ℝ → ℂ) :
    spectralWKBFrame R chi p v R =
      spectralWKBState chi (p R) (v R) (spectralWKBInitialAmplitude (p R)) 0 := by
  simp only [spectralWKBFrame,spectralWKBAmplitude_initial,spectralWKBPhase,
    intervalIntegral.integral_same,mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBInitialCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual solution enters a strict Robin cone when its initial growing
coefficient has the Airy margin and the residual and reflected branch are small. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_initial_relative_bounds
    (eps : ℝ) (heps : 0 < eps) (R E : ℝ) (hRE : R ≤ E) (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hH : MonotoneOn (fun r => (spectralWKBPhase R 1 p r).re) (Icc R E))
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (-(p r)^2) (q r)) r)
    (hN : 0 < spectralShellNorm (k R) (q R))
    (ha : spectralShellNorm (k R) (q R)/8 ≤
      ‖spectralScalarWronskian (q R) (spectralWKBFrame R (-1) p v R)/(-2)‖)
    (hsmallError :
      let J := ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2
      let H := (spectralWKBPhase R 1 p E).re
      (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H) ≤ min (1/16) (eps/40)) :
    ((q E).1 ≠ 0 ∧
      ‖(q E).2-homogeneousSpectralWKBLog 1 (p E) (v E)*(q E).1‖ ≤
        eps*‖p E‖*‖(q E).1‖) ∧
      (1/16 : ℝ)*Real.exp ((spectralWKBPhase R 1 p E).re)*
        spectralShellNorm (k R) (q R) ≤ (k E)*‖(q E).1‖ := by
  let D := spectralWKBFrame R 1 p v
  let U := spectralWKBFrame R (-1) p v
  let H := (spectralWKBPhase R 1 p E).re
  let J := ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2
  let N := spectralShellNorm (k R) (q R)
  let a := spectralScalarWronskian (q R) (U R)/(-2)
  let b := spectralScalarWronskian (D R) (q R)/(-2)
  have hRI : R ∈ Icc R E := ⟨le_rfl,hRE⟩
  have hEI : E ∈ Icc R E := ⟨hRE,le_rfl⟩
  have hpn (r : ℝ) (hr : r ∈ Icc R E) : p r ≠ 0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  have hDR : spectralShellNorm (k R) (D R) ≤ 5/2 := by
    dsimp only [D]
    rw [spectralWKBFrame_initial]
    simpa only [Complex.zero_re,Real.exp_zero,mul_one] using
      spectralWKBState_shell_bound 1 (p R) (v R) (spectralWKBInitialAmplitude (p R)) 0
        (k R) (hk0 R hRI) (hkp R hRI)
        (spectralWKBInitialAmplitude_normalization (p R) (hpn R hRI)) (by norm_num) (hsmall R hRI)
  have hUE : spectralShellNorm (k E) (U E) ≤ (5/2 : ℝ)*Real.exp (-H) := by
    have hb := spectralWKBState_shell_bound (-1) (p E) (v E)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v E)
      (spectralWKBPhase R (-1) p E) (k E) (hk0 E hEI) (hkp E hEI)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hpn hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hpn R hRI)) E hEI)
      (by norm_num) (hsmall E hEI)
    simpa only [U,spectralWKBFrame,spectralWKBPhase,H,neg_mul,one_mul,Complex.neg_re] using hb
  have hb : ‖b‖ ≤ (5/2 : ℝ)/2*N := by
    dsimp only [b]
    rw [norm_div]
    norm_num only [norm_neg,Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have hw := spectralScalarWronskian_shell_bound (k R) (hk0 R hRI) (D R) (q R)
    nlinarith [mul_le_mul_of_nonneg_right hDR hN.le]
  have herr := spectralWKB_initial_action_error R E hRE 1 (by norm_num)
    p v w q k hp hv hw hq hk hk0 hkp hpD hvD hsmall hH
    (fun t ht => by simpa only [one_pow,neg_one_mul] using hODE t ht)
  dsimp only at herr
  simp only [mul_one] at herr
  have he : spectralShellNorm (k E) (q E-(a • D E+b • U E)) ≤
      ((25/4 : ℝ)*Real.exp J*J)*Real.exp H*N := by
    change spectralShellNorm (k E) (q E-(a • D E+b • U E)) ≤
      ((25/4 : ℝ)*N)*Real.exp (H+J)*J at herr
    rw [Real.exp_add] at herr
    convert herr using 1 <;> first | rfl | ring
  have hclose := spectralGrowingBranch_error (k E) (5/2) H N
    ((25/4 : ℝ)*Real.exp J*J) (hk0 E hEI) (by norm_num) hN.le a b (D E) (U E) (q E) hUE hb he
  have hvalue := spectralWKBFrame_value_norm R E hRE 1 p v hp hv hpn hpD (k E) E
    (hk0 E hEI) (hkp E hEI) hEI
  have hlog := spectralWKB_log_bound 1 (p E) (v E) (hpn E hEI) (by norm_num) (hsmall E hEI)
  have hc := spectralGrowingBranch_relative_cone (k E) H N
    ((25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H)) (hk0 E hEI) hN eps heps
    hsmallError a (homogeneousSpectralWKBLog 1 (p E) (v E)) (D E) (q E)
    (by rfl) hvalue (by simpa only [hkp E hEI] using hlog) ha (by norm_num only at hclose ⊢; exact hclose)
  refine ⟨?_,?_⟩
  · simpa only [hkp E hEI] using hc
  · exact spectralGrowingBranch_value_lower (k E) H N
      ((25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H)) (hk0 E hEI) hN.le
      ((le_min_iff.mp hsmallError).1) a (D E) (q E) hvalue ha
      (by norm_num only at hclose ⊢; exact hclose)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBReflectedCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The growing-coefficient and residual criteria give a Robin cone at
the physical inner endpoint after reflection. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_reflected_relative_bounds
    (eps : ℝ) (heps : 0 < eps) (R E : ℝ) (hRE : R ≤ E)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hpositive : ∀ r ∈ Icc R E, 0 ≤ (p r).re)
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (-(p r)^2) (q r)) r)
    (hN : 0 < spectralShellNorm (k E) (q E))
    (ha : spectralShellNorm (k E) (q E)/8 ≤
      ‖spectralScalarWronskian ((Complex.sqrt (p E))⁻¹,
        (p E-v E/(2*p E))*(Complex.sqrt (p E))⁻¹) (q E)/(-2)‖)
    (herror :
      let J := ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2
      let H := (∫ t in R..E, p t).re
      (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H) ≤ min (1/16) (eps/40)) :
    ((q R).1 ≠ 0 ∧ ‖(q R).2+(p R+v R/(2*p R))*(q R).1‖ ≤
      eps*‖p R‖*‖(q R).1‖) ∧
      (1/16 : ℝ)*Real.exp ((∫ t in R..E, p t).re)*
        spectralShellNorm (k E) (q E) ≤ (k R)*‖(q R).1‖ := by
  let j := fun t : ℝ => R+E-t
  have hj (t : ℝ) (ht : t ∈ Icc R E) : j t ∈ Icc R E := by
    dsimp only [j]
    constructor <;> linarith [ht.1,ht.2]
  have hjo (t : ℝ) (ht : t ∈ Ioo R E) : j t ∈ Ioo R E := by
    dsimp only [j]
    constructor <;> linarith [ht.1,ht.2]
  have hjc : Continuous j := continuous_const.sub continuous_id
  let P := fun t => p (j t)
  let V := fun t => -v (j t)
  let W := fun t => w (j t)
  let K := fun t => k (j t)
  let Q := spectralScalarReflect R E q
  have hPc : ContinuousOn P (Icc R E) := hp.comp hjc.continuousOn hj
  have hVc : ContinuousOn V (Icc R E) := (hv.comp hjc.continuousOn hj).neg
  have hWc : ContinuousOn W (Icc R E) := hw.comp hjc.continuousOn hj
  have hKc : ContinuousOn K (Icc R E) := hk.comp hjc.continuousOn hj
  have hQc : ContinuousOn Q (Icc R E) :=
    ((hq.comp hjc.continuousOn hj).fst).prodMk ((hq.comp hjc.continuousOn hj).snd.neg)
  have hPD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt P (V t) t := by
    have hh := (hpD (j t) (hjo t ht)).scomp t ((hasDerivAt_id t).const_sub (R+E))
    simpa only [P,V,j,Function.comp_def,neg_one_smul] using hh
  have hVD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt V (W t) t := by
    have hh := ((hvD (j t) (hjo t ht)).scomp t ((hasDerivAt_id t).const_sub (R+E))).neg
    change HasDerivAt (fun x => -v (j x)) (-((-1 : ℝ) • w (j t))) t at hh
    simpa only [V,W,j,neg_one_smul,neg_neg] using hh
  have hQODE (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt Q (spectralScalarField (-(1 : ℂ)^2*(P t)^2) (Q t)) t := by
    simpa only [one_pow,neg_one_mul] using
      spectralScalarReflect_hasDerivAt R E t q (-(P t)^2) (hODE (j t) (hjo t ht))
  have hmono : MonotoneOn (fun t => (spectralWKBPhase R 1 P t).re) (Icc R E) :=
    spectralWKBPhase_monotone R E hRE 1 P hPc (fun t ht => by
      simpa only [one_mul] using hpositive (j t) (hj t ⟨ht.1.le,ht.2.le⟩))
  have hNR : 0 < spectralShellNorm (K R) (Q R) := by
    simpa only [K,Q,j,spectralScalarReflect_norm,add_sub_cancel_left] using hN
  have haR : spectralShellNorm (K R) (Q R)/8 ≤
      ‖spectralScalarWronskian (Q R) (spectralWKBFrame R (-1) P V R)/(-2)‖ := by
    have he : spectralScalarWronskian (Q R) (spectralWKBFrame R (-1) P V R) =
        spectralScalarWronskian ((Complex.sqrt (p E))⁻¹,
          (p E-v E/(2*p E))*(Complex.sqrt (p E))⁻¹) (q E) := by
      rw [spectralWKBFrame_initial]
      simp only [Q,spectralScalarReflect,P,V,j,add_sub_cancel_left,spectralWKBState,
        spectralWKBValue,Complex.exp_zero,mul_one,spectralWKBInitialAmplitude,
        homogeneousSpectralWKBLog,spectralScalarWronskian]
      ring
    rw [he]
    simpa only [K,Q,j,spectralScalarReflect_norm,add_sub_cancel_left] using ha
  have herr :
      let J := ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (P t) (V t) (W t)‖/(K t)^2
      let H := (spectralWKBPhase R 1 P E).re
      (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H) ≤ min (1/16) (eps/40) := by
    dsimp only [P,V,W,K,j]
    rw [spectralWKB_reflected_residual_integral,spectralWKB_reflected_phase]
    exact herror
  have hc := spectralWKB_initial_relative_bounds eps heps R E hRE P V W Q K
    hPc hVc hWc hQc hKc (fun t ht => hk0 (j t) (hj t ht))
    (fun t ht => hkp (j t) (hj t ht)) hPD hVD
    (fun t ht => by simpa only [V,norm_neg] using hsmall (j t) (hj t ht)) hmono (fun t ht => by simpa only [one_pow,neg_one_mul] using hQODE t ht) hNR haR herr
  have hres : (Q E).2-homogeneousSpectralWKBLog 1 (P E) (V E)*(Q E).1 =
      -((q R).2+(p R+v R/(2*p R))*(q R).1) := by
    simp only [Q,spectralScalarReflect,P,V,j,add_sub_cancel_right,homogeneousSpectralWKBLog]
    ring
  rw [hres,norm_neg] at hc
  simpa only [Q,spectralScalarReflect,P,K,j,add_sub_cancel_right,add_sub_cancel_left,
    spectralScalarReflect_norm,spectralWKB_reflected_phase,spectralShellNorm,norm_neg] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleReflectedCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The forbidden Liouville equation satisfies the inner Robin cone
under the turning-coefficient and error criteria. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_reflected_relative_bounds (eps : ℝ) (heps : 0 < eps) (h b eta omega gamma R E : ℝ)
    (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖^3)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t)
    (hN : 0 < spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum (-1) h b eta omega gamma E‖) (q E))
    (ha :
      let p := spectralLiouvilleMomentum (-1) h b eta omega gamma E
      spectralShellNorm (Real.sqrt ‖p‖) (q E)/8 ≤
        ‖spectralScalarWronskian ((Complex.sqrt p)⁻¹,
          (p+(spectralLiouvilleSlope eta E : ℂ)/(4*p^2))*(Complex.sqrt p)⁻¹) (q E)/(-2)‖)
    (herror :
      let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
      let J := ∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
      let H := (∫ t in R..E, p t).re
      (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H) ≤ min (1/16) (eps/40)) :
    let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
    ((q R).1 ≠ 0 ∧ ‖(q R).2+(p R-(spectralLiouvilleSlope eta R : ℂ)/(4*(p R)^2))*(q R).1‖ ≤
      eps*‖p R‖*‖(q R).1‖) ∧
      (1/16 : ℝ)*Real.exp ((∫ t in R..E, p t).re)*
        spectralShellNorm (Real.sqrt ‖p E‖) (q E) ≤ Real.sqrt ‖p R‖*‖(q R).1‖ := by
  dsimp only
  have hs : (-1 : ℝ)^2 = 1 := by norm_num
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  let D := fun t => (((-1 : ℝ) : ℂ))*(spectralLiouvilleSlope eta t : ℂ)
  let B := fun t => (((-1 : ℝ) : ℂ))*(spectralLiouvilleSecond eta t : ℂ)
  let v := fun t => D t/(2*p t)
  let w := fun t => B t/(2*p t)-(D t)^2/(4*(p t)^3)
  let k := fun t => Real.sqrt ‖p t‖
  have ht0 (t : ℝ) (ht : t ∈ Icc R E) : 0<t := hR.trans_le ht.1
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t :=
    spectralLiouvilleMomentum_hasDerivAt (-1) h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hvD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt v (w t) t :=
    spectralLiouvilleMomentumSlope_hasDerivAt (-1) h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := fun t ht => (hvD t ht).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have hh := hF t ht
      rw [he,mul_zero] at hh
      exact lt_irrefl _ hh
    have hk := spectralWKBSqrt_frequency_lower (-1)
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    exact norm_pos_iff.mp ((Real.sqrt_pos.2 (abs_pos.2 hf)).trans_le hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc R E) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hb : ContinuousOn (spectralLiouvilleSecond eta) (Icc R E) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hB : ContinuousOn B (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hb)
  have hw : ContinuousOn w (Icc R E) :=
    (hB.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hpn t ht))).sub
      ((hD.pow 2).div (continuousOn_const.mul (hp.pow 3))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hk : ContinuousOn k (Icc R E) := Real.continuous_sqrt.comp_continuousOn hp.norm
  have hk0 (t : ℝ) (ht : t ∈ Icc R E) : 0<k t := Real.sqrt_pos.2 (norm_pos_iff.mpr (hpn t ht))
  have hk2 (t : ℝ) : (k t)^2=‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  have hsign : |(-1 : ℝ)|=1 := by norm_num
  have hsv (t : ℝ) (ht : t ∈ Icc R E) : ‖v t‖≤‖p t‖^2 := by
    have hpos : 0<‖p t‖ := norm_pos_iff.mpr (hpn t ht)
    dsimp only [v,D]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,hsign,
      one_mul,Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0<2*‖p t‖)).mpr
    nlinarith [hsmall t ht]
  have hqD (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (-(p t)^2) (q t)) t := by
    have hsq : (p t)^2 = (-1 : ℂ)*
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) :=
      by simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_neg,Complex.ofReal_one] using
        spectralComplexSqrt_sq (spectralWKBSquaredMomentum (-1)
          (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma)
    have he : -(p t)^2 =
        (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ) := by
      rw [hsq]
      ring
    rw [he]
    exact hODE t ht
  have hvform (t : ℝ) : v t/(2*p t) = -(spectralLiouvilleSlope eta t : ℂ)/(4*(p t)^2) := by
    dsimp only [v,D]
    simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
    ring
  have ha' : spectralShellNorm (k E) (q E)/8 ≤
      ‖spectralScalarWronskian ((Complex.sqrt (p E))⁻¹,
        (p E-v E/(2*p E))*(Complex.sqrt (p E))⁻¹) (q E)/(-2)‖ := by
    rw [hvform]
    simpa only [p,k,neg_div,sub_neg_eq_add] using ha
  have herr :
      let J := ∫ t in R..E, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2
      let H := (∫ t in R..E, p t).re
      (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H) ≤ min (1/16) (eps/40) := by
    dsimp only
    simp only [hk2]
    simpa only [p,v,w,D,B,spectralLiouvilleResidual] using herror
  have hc := spectralWKB_reflected_relative_bounds eps heps R E hRE p v w q k hp hv hw hq hk hk0
    (fun t _ => hk2 t) (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩)
    (fun t ht => hvD t ⟨ht.1.le,ht.2.le⟩) hsv
    (fun t _ => spectralComplexSqrt_re_nonneg _) hqD hN ha' herr
  rw [hvform] at hc
  simpa only [p,neg_div,← sub_eq_add_neg] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleUniformError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Endpoint bounds control the reflected WKB error uniformly when the
left endpoint moves through a fixed shell. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouvilleConeError_uniform (h b eta omega gamma R B E eps : ℝ)
    (hR : 0 < R) (hRB : R ≤ B) (hBE : B ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hlo : spectralLiouvilleConeError h b eta omega gamma R E ≤ eps)
    (hhi : spectralLiouvilleConeError h b eta omega gamma B E ≤ eps) :
    ∀ r ∈ Icc R B, spectralLiouvilleConeError h b eta omega gamma r E ≤ 2*eps := by
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  let j := fun t => (25/4 : ℝ)*‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/‖p t‖
  let J := fun r => ∫ t in r..E, j t
  let H := fun r => (∫ t in r..E, p t).re
  have hRE := hRB.trans hBE
  have hjc : ContinuousOn j (Icc R E) := by
    have hc := (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma R E
      (by norm_num) hR hF).2.const_mul (25/4 : ℝ)
    convert hc using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    dsimp only [j,p]
    ring
  have hj0 : ∀ t, 0 ≤ j t := fun _ => by dsimp only [j] <;> positivity
  have hJn (r : ℝ) (hr : r ∈ Icc R E) : 0 ≤ J r :=
    intervalIntegral.integral_nonneg_of_forall hr.2 hj0
  have hJa (r : ℝ) (hr : r ∈ Icc R E) : J r ≤ J R :=
    intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Filter.Eventually.of_forall hj0) (hjc.intervalIntegrable_of_Icc hRE)
  have hHa : AntitoneOn H (Icc R E) := spectralLiouville_action_antitone h b eta omega gamma R E hR hF
  change (25/4 : ℝ)*Real.exp (J R)*J R+(25/8)*Real.exp (-2*H R) ≤ eps at hlo
  change (25/4 : ℝ)*Real.exp (J B)*J B+(25/8)*Real.exp (-2*H B) ≤ eps at hhi
  have hlow : (25/4 : ℝ)*Real.exp (J R)*J R ≤ eps := by
    have hp : 0 ≤ (25/8 : ℝ)*Real.exp (-2*H R) := by positivity
    linarith
  have hhigh : (25/8 : ℝ)*Real.exp (-2*H B) ≤ eps := by
    have hp : 0 ≤ (25/4 : ℝ)*Real.exp (J B)*J B :=
      mul_nonneg (by positivity) (hJn B ⟨hRB,hBE⟩)
    linarith
  intro r hr
  have hrE : r ∈ Icc R E := ⟨hr.1,hr.2.trans hBE⟩
  have hJ := hJa r hrE
  have hH := hHa hrE ⟨hRB,hBE⟩ hr.2
  have hterm1 : (25/4 : ℝ)*Real.exp (J r)*J r ≤ (25/4 : ℝ)*Real.exp (J R)*J R := by
    have hJr := hJn r hrE
    gcongr
  have hterm2 : (25/8 : ℝ)*Real.exp (-2*H r) ≤ (25/8 : ℝ)*Real.exp (-2*H B) := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  change (25/4 : ℝ)*Real.exp (J r)*J r+(25/8)*Real.exp (-2*H r) ≤ 2*eps
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReverseTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Wronskian duality turns a forward bound for all scalar solutions into a
reverse bound. The comparison basis is constructed, not assumed. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_eq (a b : ℝ) (hab : a≤ b) (V : ℝ → ℂ)
    (D U : ℝ → ℂ × ℂ) (hD : ContinuousOn D (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hDD : ∀ t ∈ Ioo a b, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hUD : ∀ t ∈ Ioo a b, HasDerivAt U (spectralScalarField (V t) (U t)) t) :
    spectralScalarWronskian (D b) (U b)=spectralScalarWronskian (D a) (U a) := by
  have hc : ContinuousOn (fun t => spectralScalarWronskian (D t) (U t)) (Icc a b) :=
    (hD.fst.mul hU.snd).sub (hD.snd.mul hU.fst)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) := spectralScalarWronskian_hasDerivAt D U (V t) t
    (hDD t ht) (hUD t ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    (intervalIntegrable_const (c := (0 : ℂ)))
  simpa only [intervalIntegral.integral_zero,sub_eq_zero] using he.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local uniqueness from two constructed comparison solutions and conserved
Wronskians. No global coefficient extension is required. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_unique_right (a b : ℝ) (hab : a≤b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Ioo a b, HasDerivAt p (spectralScalarField (V t) (p t)) t)
    (hinit : q a=p a) : q b=p b := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV (1,0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,1)
  have hDD' (t : ℝ) (ht : t ∈ Ioo a b) := hDD t ⟨ht.1.le,ht.2.le⟩
  have hUD' (t : ℝ) (ht : t ∈ Ioo a b) := hUD t ⟨ht.1.le,ht.2.le⟩
  have hW := spectralScalarWronskian_eq a b hab V D U hD.continuousOn hU.continuousOn hDD' hUD'
  rw [hDa,hUa] at hW
  have hWb : spectralScalarWronskian (D b) (U b)=1 := by simpa only [spectralScalarWronskian,mul_one,mul_zero,sub_zero] using hW
  have hqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD hUD'
  have hpU := spectralScalarWronskian_eq a b hab V p U hp hU.continuousOn hpD hUD'
  have hDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq hDD' hqD
  have hDp := spectralScalarWronskian_eq a b hab V D p hD.continuousOn hp hDD' hpD
  have he1 : spectralScalarWronskian (q b) (U b)=spectralScalarWronskian (p b) (U b) := by
    rw [hqU,hinit,hpU]
  have he2 : spectralScalarWronskian (D b) (q b)=spectralScalarWronskian (D b) (p b) := by
    rw [hDq,hinit,hDp]
  have hqd := spectralScalarWronskian_decomposition (D b) (U b) (q b) 1 one_ne_zero hWb
  have hpd := spectralScalarWronskian_decomposition (D b) (U b) (p b) 1 one_ne_zero hWb
  rw [he1,he2] at hqd
  exact hqd.symm.trans hpd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarNonzero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero scalar Cauchy solution cannot vanish at an earlier point. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_ne_zero_of_right (a b : ℝ) (hab : a ≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hb : q b ≠ 0) : q a ≠ 0 := by
  intro ha
  have he := spectralScalar_unique_right a b hab V hV q (fun _ => 0) hq continuousOn_const
    hD (fun t _ => by simpa only [spectralScalarField,Prod.fst_zero,Prod.snd_zero,mul_zero,neg_zero,
      Prod.mk_zero_zero] using hasDerivAt_const t (0 : ℂ × ℂ)) ha
  exact hb he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDerivativeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivative bounds near and away from the unique Liouville turning point. -/

namespace DefocusingNLS

theorem spectralLiouvilleSlope_near (eta r₀ r : ℝ) (heta : 0≤eta)
    (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r≤2*r₀) :
    spectralLiouvilleSlope eta r₀/8≤ spectralLiouvilleSlope eta r ∧
      spectralLiouvilleSlope eta r≤8*spectralLiouvilleSlope eta r₀ := by
  have hrp : 0 < r := by linarith
  have hL : 0≤2*(eta+99/4) := by positivity
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ r₀/2) hr 3
  have hu := pow_le_pow_left₀ hrp.le hr' 3
  norm_num only [div_pow, mul_pow] at hl hu
  have h1 := div_le_div_of_nonneg_left hL (by positivity : 0 < r₀^3/8) hl
  have h2 := div_le_div_of_nonneg_left hL (by positivity : 0 < r^3) hu
  have he1 : 2*(eta+99/4)/(r₀^3/8)=8*(2*(eta+99/4)/r₀^3) := by ring
  have he2 : 2*(eta+99/4)/(8*r₀^3)=(2*(eta+99/4)/r₀^3)/8 := by ring
  rw [he1] at h1
  rw [he2] at h2
  dsimp only [spectralLiouvilleSlope]
  constructor <;> linarith

theorem spectralLiouvilleSecond_relative (eta r : ℝ) (heta : 0≤eta) (hr : 0 < r) :
    |spectralLiouvilleSecond eta r|≤(3/r)*spectralLiouvilleSlope eta r := by
  have hterm : 0≤6*(eta+99/4)/r^4 := by positivity
  have hnorm : |(1/8 : ℝ)-6*(eta+99/4)/r^4|≤|1/8|+|6*(eta+99/4)/r^4| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (1/8 : ℝ) (6*(eta+99/4)/r^4)
  simp only [abs_of_nonneg hterm,abs_of_nonneg (by norm_num : (0 : ℝ)≤1/8)] at hnorm
  have he : (3/r)*spectralLiouvilleSlope eta r=3/8+6*(eta+99/4)/r^4 := by
    dsimp only [spectralLiouvilleSlope]
    field_simp [hr.ne']
    ring
  dsimp only [spectralLiouvilleSecond]
  rw [he]
  linarith

theorem spectralLiouvilleSecond_near (eta r₀ r : ℝ) (heta : 0≤eta)
    (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) :
    |spectralLiouvilleSecond eta r|≤(6/r₀)*spectralLiouvilleSlope eta r := by
  have hrp : 0 < r := by linarith
  have hs : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hd : 3/r≤6/r₀ := (div_le_div_iff₀ hrp hr₀).mpr (by linarith)
  exact (spectralLiouvilleSecond_relative eta r heta hrp).trans (mul_le_mul_of_nonneg_right hd hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFrequencyGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Linear control of the actual frequency on the fixed-size turning annulus. -/

open Set
namespace DefocusingNLS

theorem spectralTurningFrequency_growth (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hr' : r≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (spectralLiouvilleSlope eta r₀/8)*(r-r₀)≤
      homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    homogeneousSpectralLocalizationFrequency h b eta omega r≤
      (8*spectralLiouvilleSlope eta r₀)*(r-r₀) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hp (t : ℝ) (ht : t ∈ Icc r₀ r) : 0<t := hr₀.trans_le ht.1
  have hd (t : ℝ) (ht : t ∈ Icc r₀ r) :
      HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hp t ht)
  have hc : ContinuousOn F (Icc r₀ r) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc r₀ r)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbounds (t : ℝ) (ht : t ∈ Icc r₀ r) :=
    spectralLiouvilleSlope_near eta r₀ t heta hr₀ (by linarith [ht.1]) (ht.2.trans hr')
  have hl := (convex_Icc r₀ r).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).1)
    r₀ ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  have hu := (convex_Icc r₀ r).image_sub_le_mul_sub_of_deriv_le hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).2)
    r₀ ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  dsimp only [F] at hl hu
  rw [hz,sub_zero] at hl hu
  exact ⟨hl,hu⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact identities and a uniform quadratic error for the Liouville frequency
at its unique turning point. These identify the rescaled limiting equation. -/

namespace DefocusingNLS

theorem spectralTurningFrequency_identity (h b eta omega r₀ r : ℝ)
    (hr₀ : r₀≠0) (hr : r≠0)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    homogeneousSpectralLocalizationFrequency h b eta omega r=
      (r₀^2/16)*((r/r₀)^2-1)+((eta+99/4)/r₀^2)*(1-(r₀/r)^2) := by
  have hz : b-h*omega=(eta+99/4)/r₀^2-r₀^2/16 := by
    dsimp only [homogeneousSpectralLocalizationFrequency] at hzero
    linarith
  dsimp only [homogeneousSpectralLocalizationFrequency]
  calc
    _ = r^2/16+(b-h*omega)-(eta+99/4)/r^2 := by ring
    _ = _ := by rw [hz]; field_simp <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningForbiddenGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative potential bounds on the forbidden side of the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralTurning_forbidden_growth (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r ≤ r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (spectralLiouvilleSlope eta r₀/8)*(r₀-r)≤
      -homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    -homogeneousSpectralLocalizationFrequency h b eta omega r≤
      (8*spectralLiouvilleSlope eta r₀)*(r₀-r) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hp (t : ℝ) (ht : t ∈ Icc r r₀) : 0<t := by linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ Icc r r₀) :
      HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hp t ht)
  have hc : ContinuousOn F (Icc r r₀) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc r r₀)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbounds (t : ℝ) (ht : t ∈ Icc r r₀) :=
    spectralLiouvilleSlope_near eta r₀ t heta hr₀ (hr.trans ht.1) (by linarith [ht.2])
  have hl := (convex_Icc r r₀).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).1)
    r ⟨le_rfl,hr'⟩ r₀ ⟨hr',le_rfl⟩ hr'
  have hu := (convex_Icc r r₀).image_sub_le_mul_sub_of_deriv_le hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).2)
    r ⟨le_rfl,hr'⟩ r₀ ⟨hr',le_rfl⟩ hr'
  dsimp only [F] at hl hu
  rw [hz,zero_sub] at hl hu
  exact ⟨hl,hu⟩

theorem spectralTurning_forbidden_far (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 0 < r) (hrr : r ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    r₀^2/32≤-homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    spectralLiouvilleSlope eta r≤
      4*(-homogeneousSpectralLocalizationFrequency h b eta omega r)/r := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hr02 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hsq : 4*r^2 ≤ r₀^2 := by nlinarith
  let L := eta+99/4
  have hL : 0≤L := by dsimp only [L] <;> positivity
  have hdiv : 4*L/r₀^2≤L/r^2 := by
    apply (div_le_div_iff₀ hr02 hr2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hL]
  have hdiv' : 4*(L/r₀^2)≤L/r^2 := by simpa only [mul_div_assoc] using hdiv
  have hterm : 0≤L/r₀^2 := div_nonneg hL hr02.le
  have he : homogeneousSpectralLocalizationFrequency h b eta omega r=
      r^2/16-r₀^2/16+L/r₀^2-L/r^2 := by
    rw [spectralTurningFrequency_identity h b eta omega r₀ r hr₀.ne' hr.ne' hz]
    dsimp only [L]
    field_simp
    ring
  constructor
  · rw [he]
    linarith only [hsq,hdiv',hterm,hr02]
  · apply (le_div_iff₀ hr).mpr
    have hg : spectralLiouvilleSlope eta r*r=r^2/8+2*L/r^2 := by
      dsimp only [spectralLiouvilleSlope,L]
      field_simp [hr.ne']
    rw [hg,he]
    simp only [mul_div_assoc]
    linarith only [hsq,hdiv',hterm,hr02]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningActionGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The forbidden action tends to infinity with the turning radius, already
on the segment between the fixed shell and half the turning radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_far_momentum_re_lower (h b eta omega gamma r₀ r : ℝ)
    (heta : 0 ≤ eta) (hr₀ : 0 < r₀) (hr : 0 < r) (hrr : r ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀ = 0) :
    r₀/16 ≤ (spectralLiouvilleMomentum (-1) h b eta omega gamma r).re := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma r
  have hfar := (spectralTurning_forbidden_far h b eta omega r₀ r heta hr₀ hr hrr hz).1
  have hFp : 0 < -F := by dsimp only [F] <;> nlinarith [sq_pos_of_pos hr₀]
  have he : spectralWKBSquaredMomentum (-1) F gamma = ((-F : ℝ) : ℂ)+Complex.I*((-gamma : ℝ) : ℂ) := by
    dsimp only [spectralWKBSquaredMomentum]
    push_cast
    ring
  have hre : (2/3 : ℝ)*‖p‖ ≤ p.re := by
    dsimp only [p,spectralLiouvilleMomentum]
    rw [he]
    exact spectralComplexSqrt_re_two_thirds (-F) (-gamma) hFp
  have hsq : ‖p‖^2 = ‖spectralWKBSquaredMomentum (-1) F gamma‖ := spectralComplexSqrt_norm_sq _
  have hnorm : -F ≤ ‖p‖^2 := (neg_le_abs F).trans (by
    rw [hsq]
    exact spectralWKBSquaredMomentum_norm_lower (-1) F gamma (by norm_num))
  have hplower : r₀/8 ≤ ‖p‖ := by nlinarith [norm_nonneg p]
  change r₀/16 ≤ p.re
  linarith

theorem spectralTurning_forbidden_action_lower (h b eta omega gamma r₀ R E : ℝ)
    (heta : 0 ≤ eta) (hr₀ : 0 < r₀) (hR : 0 < R)
    (hRfour : R ≤ r₀/4) (hEhalf : r₀/2 ≤ E) (hEturn : E < r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀ = 0) :
    r₀^2/64 ≤ (∫ t in R..E, spectralLiouvilleMomentum (-1) h b eta omega gamma t).re := by
  let p := spectralLiouvilleMomentum (-1) h b eta omega gamma
  have hRE : R ≤ E := by linarith
  have hRh : R ≤ r₀/2 := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc R E) :
      0 < (-1)*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (hR.trans_le ht.1) hr₀ (ht.2.trans_lt hEturn)
    rw [hz] at hh
    linarith
  have hpc : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt (-1) h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  have hrc : ContinuousOn (fun t => (p t).re) (Icc R E) :=
    Complex.continuous_re.comp_continuousOn hpc
  have hi₁ : IntervalIntegrable (fun t => (p t).re) volume R (r₀/2) :=
    (hrc.mono (Icc_subset_Icc le_rfl hEhalf)).intervalIntegrable_of_Icc hRh
  have hi₂ : IntervalIntegrable (fun t => (p t).re) volume (r₀/2) E :=
    (hrc.mono (Icc_subset_Icc hRh le_rfl)).intervalIntegrable_of_Icc hEhalf
  have hlow : (r₀/2-R)*(r₀/16) ≤ ∫ t in R..r₀/2, (p t).re := by
    calc
      _ = ∫ _t in R..r₀/2, r₀/16 := by
        simp only [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on hRh intervalIntegrable_const hi₁
        (fun t ht => spectralTurning_far_momentum_re_lower h b eta omega gamma r₀ t
          heta hr₀ (hR.trans_le ht.1) ht.2 hz)
  have hpos : 0 ≤ ∫ t in r₀/2..E, (p t).re := intervalIntegral.integral_nonneg hEhalf
    (fun t _ => spectralComplexSqrt_re_nonneg _)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hreal : (∫ t in R..E, p t).re = ∫ t in R..E, (p t).re := by
    exact (intervalIntegral.intervalIntegral_re (hpc.intervalIntegrable_of_Icc hRE)).symm
  change r₀^2/64 ≤ (∫ t in R..E, p t).re
  rw [hreal]
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningScaleLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Airy length tends to zero as the actual turning radius escapes.
This follows directly from its defining equation, without an assumed scale limit. -/

open Filter Set Topology
namespace DefocusingNLS

theorem spectralTurningScale_cubic (eta r₀ d : ℝ) (hr₀ : 0 < r₀)
    (hd : 0≤d) (heta : 0≤eta)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) : r₀*d^3≤8 := by
  have hn : 0≤(2*(eta+99/4)/r₀^3)*d^3 := by positivity
  nlinarith

theorem spectralTurningScale_lt (eta r₀ d eps : ℝ) (hr₀ : 0 < r₀)
    (hd : 0≤d) (heta : 0≤eta) (heps : 0<eps) (hlarge : 8/eps^3 < r₀)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) : d<eps := by
  have hc := spectralTurningScale_cubic eta r₀ d hr₀ hd heta hscale
  have hl : 8 < r₀*eps^3 := (div_lt_iff₀ (pow_pos heps 3)).mp hlarge
  by_contra hn
  have hp := pow_le_pow_left₀ heps.le (le_of_not_gt hn) 3
  have hm := mul_le_mul_of_nonneg_left hp hr₀.le
  linarith

theorem spectralTurningScale_tendsto (eta r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0≤d n ∧ 0≤eta n ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3=1) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  filter_upwards [hdata,hr₀.eventually (eventually_gt_atTop (8/eps^3))] with n hn hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn.2.1]
  exact spectralTurningScale_lt (eta n) (r₀ n) (d n) eps hn.1 hn.2.1 hn.2.2.1 heps hl hn.2.2.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningActionLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The forbidden action diverges along every escaping turning radius,
for any fixed inner radius and fixed Airy observation point. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_forbidden_action_tendsto
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1) :
    Tendsto (fun n => (∫ t in R..(r₀ n-M*d n),
      spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t).re)
      atTop atTop := by
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩))
  have hlarge : ∀ᶠ n in atTop, (r₀ n)^2/64 ≤
      (∫ t in R..(r₀ n-M*d n),
        spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t).re := by
    filter_upwards [hdata,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hr₀.eventually (eventually_ge_atTop (max (4*R) (2*M)))] with n hn hdn hrn
    have hdp : 0 < d n := by
      apply lt_of_le_of_ne hn.2.1
      intro he
      have hsc := hn.2.2.2.2
      rw [← he] at hsc
      norm_num at hsc
    exact spectralTurning_forbidden_action_lower h (b n) (eta n) (omega n) (gamma n)
      (r₀ n) R (r₀ n-M*d n) hn.2.2.1 hn.1 hR
      (by linarith [le_trans (le_max_left (4*R) (2*M)) hrn])
      (by nlinarith [le_trans (le_max_right (4*R) (2*M)) hrn])
      (by nlinarith) hn.2.2.2.1
  have hsq := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hr₀
  have hbound : Tendsto (fun n => (r₀ n)^2/64) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) hsq
  rw [tendsto_atTop]
  intro A
  filter_upwards [hlarge,hbound.eventually (eventually_ge_atTop A)] with n hn hAn
  exact hAn.trans hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBDecreasingIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflection gives the endpoint form for decreasing momentum, as used on
 the forbidden side of a turning point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_decreasing_residual_integral (a b A B : ℝ) (hab : a≤b)
    (hA : 0≤A) (hB : 0≤B) (p g e : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ContinuousOn e (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hg0 : ∀ t ∈ Icc a b, 0≤g t) (hgB : ∀ t ∈ Icc a b, g t≤B)
    (heA : ∀ t ∈ Icc a b, |e t|≤A*g t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (-(g t/(2*p t))) t) :
    (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      5*B/(24*(p b)^3)+A/(2*p b) := by
  let R := fun t : ℝ => a+b-t
  have hR : ContinuousOn R (Icc a b) := (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo R (Icc a b) (Icc a b) := by
    intro t ht
    dsimp only [R]
    constructor <;> linarith [ht.1,ht.2]
  have hmapsO (t : ℝ) (ht : t ∈ Ioo a b) : R t ∈ Ioo a b := by
    dsimp only [R]
    constructor <;> linarith [ht.1,ht.2]
  have hD' (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => p (R t)) (g (R t)/(2*p (R t))) t := by
    have hh := (hD (R t) (hmapsO t ht)).comp t ((hasDerivAt_id t).const_sub (a+b))
    apply hh.congr_deriv
    ring
  have hb := spectralWKB_residual_integral a b A B hab hA hB
    (fun t => p (R t)) (fun t => g (R t)) (fun t => e (R t))
    (hp.comp hR hmaps) (hg.comp hR hmaps) (he.comp hR hmaps)
    (fun t ht => hp0 (R t) (hmaps ht)) (fun t ht => hg0 (R t) (hmaps ht))
    (fun t ht => hgB (R t) (hmaps ht)) (fun t ht => heA (R t) (hmaps ht)) hD'
  dsimp only [R] at hb
  have hi := intervalIntegral.integral_comp_sub_left
    (fun t => (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3)) (a+b) (a := a) (b := b)
  rw [hi] at hb
  simpa only [add_sub_cancel_right,add_sub_cancel_left] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBScaledEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Endpoint algebra for the turning scale, shared by the two outer intervals. -/

namespace DefocusingNLS

theorem spectralWKB_scaled_endpoint (r₀ d M p g : ℝ)
    (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M) (hp : 0<p) (hg : 0≤g)
    (hscale : g*d^3=1) (hlow : (g/8)*(M*d)≤p^2) :
    5*(8*g)/(24*p^3)+(6/r₀)/(2*p)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let s := Real.sqrt (M/8)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hprod : s≤p*d := by
    apply Real.sqrt_le_iff.2
    refine ⟨mul_nonneg hp.le hd.le,?_⟩
    have hl := mul_le_mul_of_nonneg_right hlow (sq_nonneg d)
    have he : (g/8*(M*d))*d^2=M/8 := by
      calc
        _ = M/8*(g*d^3) := by ring
        _ = M/8 := by rw [hscale,mul_one]
    rw [he] at hl
    simpa only [mul_pow] using hl
  have hcube := pow_le_pow_left₀ hs.le hprod 3
  have hgp : g*s^3≤p^3 := by
    calc
      _ ≤ g*(p*d)^3 := mul_le_mul_of_nonneg_left hcube hg
      _ = p^3*(g*d^3) := by ring
      _ = p^3 := by rw [hscale,mul_one]
  have h1 : g/p^3≤1/s^3 := (div_le_div_iff₀ (pow_pos hp 3) (pow_pos hs 3)).mpr (by simpa using hgp)
  have h2 : 1/p≤d/s := (div_le_div_iff₀ hp hs).mpr (by simpa only [one_mul,mul_comm d p] using hprod)
  calc
    _ = (5/3)*(g/p^3)+(3/r₀)*(1/p) := by ring
    _ ≤ (5/3)*(1/s^3)+(3/r₀)*(d/s) := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by dsimp only [s] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNegativeIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The near-turning forbidden interval has the same uniform residual error. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_negative_scaled_integral (h b eta omega r₀ d M a : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (ha : r₀/2≤a) (hac : a ≤ r₀-M*d)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in a..(r₀-M*d), (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
        (Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^3))≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let c := r₀-M*d
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hc : c < r₀ := by dsimp only [c] <;> nlinarith
  have ha0 : 0<a := by linarith
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha0.trans_le ht.1
  have hF0 (t : ℝ) (ht : t ∈ Icc a c) : F t<0 := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (ht0 t ht) hr₀ (ht.2.trans_lt hc)
    simpa only [hz] using hh
  have hFD (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (ht0 t ht)
  have hFc : ContinuousOn F (Icc a c) := fun t ht => (hFD t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hec : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hB : 0≤8*spectralLiouvilleSlope eta r₀ := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  have hint := spectralWKB_decreasing_residual_integral a c (6/r₀)
    (8*spectralLiouvilleSlope eta r₀) hac (by positivity) hB
    (fun t => Real.sqrt (-F t)) (spectralLiouvilleSlope eta) (spectralLiouvilleSecond eta)
    (Real.continuous_sqrt.comp_continuousOn hFc.neg) hgc hec
    (fun t ht => Real.sqrt_pos.2 (neg_pos.2 (hF0 t ht)))
    (fun t ht => by dsimp only [spectralLiouvilleSlope]; have := ht0 t ht; positivity)
    (fun t ht => (spectralLiouvilleSlope_near eta r₀ t heta hr₀
      (ha.trans ht.1) (by linarith [ht.2])).2)
    (fun t ht => spectralLiouvilleSecond_near eta r₀ t heta hr₀ (ha.trans ht.1))
    (fun t ht => by
      have hh := (hFD t ⟨ht.1.le,ht.2.le⟩).neg.sqrt (neg_ne_zero.mpr (hF0 t ⟨ht.1.le,ht.2.le⟩).ne)
      simpa only [Pi.neg_apply,neg_div] using hh)
  have hcC : c ∈ Icc a c := ⟨hac,le_rfl⟩
  have hp : 0<Real.sqrt (-F c) := Real.sqrt_pos.2 (neg_pos.2 (hF0 c hcC))
  have hlow := (spectralTurning_forbidden_growth h b eta omega r₀ c heta hr₀
    (ha.trans hac) hc.le hz).1
  have hpoint : (spectralLiouvilleSlope eta r₀/8)*(M*d)≤(Real.sqrt (-F c))^2 := by
    rw [Real.sq_sqrt (neg_pos.2 (hF0 c hcC)).le]
    simpa only [c,sub_sub_cancel] using hlow
  exact hint.trans (spectralWKB_scaled_endpoint r₀ d M (Real.sqrt (-F c))
    (spectralLiouvilleSlope eta r₀) hr₀ hd hM hp
    (by dsimp only [spectralLiouvilleSlope] <;> positivity) hscale hpoint)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComplexNegative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer the forbidden-side near-turning estimate to the complex momentum. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_complex_negative_integral (h b eta omega gamma r₀ d M a : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (ha : r₀/2≤a) (hac : a ≤ r₀-M*d)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in a..(r₀-M*d),
      ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let c := r₀-M*d
  have hc : c < r₀ := by dsimp only [c] <;> nlinarith
  have ha0 : 0<a := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc a c) :
      homogeneousSpectralLocalizationFrequency h b eta omega t<0 := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (ha0.trans_le ht.1) hr₀ (ht.2.trans_lt hc)
    simpa only [hz] using hh
  have hb := spectralLiouville_residual_integral_le (-1) h b eta omega gamma a c
    (by norm_num) ha0 hac (fun t ht => by simpa only [neg_one_mul] using neg_pos.2 (hF t ht))
  have he : (∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega t|)^3))=
      ∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (-homogeneousSpectralLocalizationFrequency h b eta omega t))^3) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htc : t ∈ Icc a c := by simpa only [uIcc_of_le (show a ≤ c from hac)] using ht
    dsimp only
    rw [abs_of_neg (hF t htc)]
  rw [he] at hb
  exact hb.trans (spectralTurning_negative_scaled_integral h b eta omega r₀ d M a
    heta hr₀ hd hM ha hac hz hscale)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outer residual vanishes in the order of choices used at the turn:
first the fixed cutoff grows, then the physical turning radius escapes. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningCutoffError_tendsto :
    Tendsto spectralTurningCutoffError atTop (𝓝 0) := by
  have hdiv : Tendsto (fun M : ℝ => M/8) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
  have hs := Real.tendsto_sqrt_atTop.comp hdiv
  have hc := (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hs
  have hi := tendsto_inv_atTop_zero.comp hc
  have hh := hi.const_mul (5/3 : ℝ)
  change Tendsto (fun M : ℝ => 5/(3*(Real.sqrt (M/8))^3)) atTop (𝓝 0)
  convert hh using 1
  · funext M
    dsimp only [Function.comp_def]
    ring
  · simp only [mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNegativeErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Limit of the explicit forbidden-side residual bound, with the inner
radius fixed and the Airy cutoff chosen before the escaping sequence. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningNegativeError_tendsto (M R : ℝ) (r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => spectralTurningNegativeError M R (r₀ n) (d n)) atTop
      (𝓝 (spectralTurningCutoffError M)) := by
  have hi := tendsto_inv_atTop_zero.comp hr₀
  have hnear := (hd.mul hi).const_mul (3/Real.sqrt (M/8))
  have hfar := hi.const_mul (64/R)
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => spectralTurningCutoffError M)
    atTop (𝓝 (spectralTurningCutoffError M))).add (hnear.add hfar)
  convert hlim using 1
  · funext n
    dsimp only [spectralTurningNegativeError,Function.comp_def]
    ring
  · simp only [mul_zero,add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFarBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial symbol bounds imply an integrable inverse-cubic residual. -/

namespace DefocusingNLS

theorem spectralWKB_radial_bound (r p g e : ℝ) (hr : 0 < r) (hp : 0<p)
    (hg : 0≤g) (hgp : g≤4*p^2/r) (he : |e|≤(3/r)*g) :
    (5/16 : ℝ)*g^2/p^5+|e|/(4*p^3)≤8/(r^2*p) := by
  have hge : |e|≤(3/r)*(4*p^2/r) :=
    he.trans (mul_le_mul_of_nonneg_left hgp (by positivity))
  have hsq := pow_le_pow_left₀ hg hgp 2
  calc
    _ ≤ (5/16 : ℝ)*(4*p^2/r)^2/p^5+((3/r)*(4*p^2/r))/(4*p^3) := by
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (by positivity))
        (div_le_div_of_nonneg_right hge (by positivity))
    _ = 8/(r^2*p) := by field_simp [hr.ne',hp.ne'] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningForbiddenFarIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The far forbidden residual is small uniformly down to a fixed positive radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_forbidden_far_residual (h b eta omega gamma r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 0 < r) (hrr : r ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    ‖spectralLiouvilleResidual (-1) h b eta omega gamma r‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma r‖≤64/(r₀*r^2) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let p := Real.sqrt (-F)
  obtain ⟨hFlo,hFg⟩ := spectralTurning_forbidden_far h b eta omega r₀ r heta hr₀ hr hrr hz
  have hF : F<0 := by
    have hh : 0 < r₀^2/32 := by positivity
    change r₀^2/32≤-F at hFlo
    linarith
  have hp : 0<p := Real.sqrt_pos.2 (neg_pos.2 hF)
  have hpsq : p^2=-F := Real.sq_sqrt (neg_pos.2 hF).le
  have hpr : r₀/8≤p := by nlinarith
  have hg : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hgp : spectralLiouvilleSlope eta r≤4*p^2/r := by simpa only [hpsq] using hFg
  have hbound := spectralLiouville_weighted_residual_le (-1) h b eta omega gamma r
    (by norm_num) hF.ne
  have hFt : homogeneousSpectralLocalizationFrequency h b eta omega r<0 := hF
  rw [abs_of_neg hFt] at hbound
  calc
    _ ≤ (5/16 : ℝ)*(spectralLiouvilleSlope eta r)^2/p^5+
        |spectralLiouvilleSecond eta r|/(4*p^3) := hbound
    _ ≤ 8/(r^2*p) := spectralWKB_radial_bound r p (spectralLiouvilleSlope eta r)
      (spectralLiouvilleSecond eta r) hr hp hg hgp
      (spectralLiouvilleSecond_relative eta r heta hr)
    _ ≤ 8/(r^2*(r₀/8)) := by gcongr
    _ = 64/(r₀*r^2) := by field_simp <;> ring

theorem spectralTurning_forbidden_far_integral (h b eta omega gamma r₀ a c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (ha : 0<a) (hac : a ≤ c) (hc : c ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (∫ t in a..c, ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤64/(r₀*a) := by
  have hF (t : ℝ) (ht : t ∈ Icc a c) :
      0<(-1)*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hb := (spectralTurning_forbidden_far h b eta omega r₀ t heta hr₀
      (ha.trans_le ht.1) (ht.2.trans hc) hz).1
    have hh : 0 < r₀^2/32 := by positivity
    linarith
  have hcont := (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma a c
    (by norm_num) ha hF).2
  have hpow : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc a c) :=
    (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  have hint : (∫ t in a..c, ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤
      ∫ t in a..c, (64/r₀)*(t^2)⁻¹ := by
    apply intervalIntegral.integral_mono_on hac (hcont.intervalIntegrable_of_Icc hac)
      ((continuousOn_const.mul hpow).intervalIntegrable_of_Icc hac)
    intro t ht
    have hb := spectralTurning_forbidden_far_residual h b eta omega gamma r₀ t heta hr₀
      (ha.trans_le ht.1) (ht.2.trans hc) hz
    convert hb using 1
    all_goals try with_reducible_and_instances rfl
    change (64/r₀)*(t^2)⁻¹=64/(r₀*t^2)
    ring
  rw [intervalIntegral.integral_const_mul] at hint
  calc
    _ ≤ (64/r₀)*(∫ t in a..c, (t^2)⁻¹) := hint
    _ ≤ (64/r₀)*a⁻¹ := mul_le_mul_of_nonneg_left
      (spectral_inverse_square_integral_le a c ha hac) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterNegative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated residual on the entire forbidden side of a turning point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_outer_negative_error (h b eta omega gamma r₀ d M a : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M) (ha : 0<a)
    (hahalf : a ≤ r₀/2) (hMd : M*d ≤ r₀/2)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in a..(r₀-M*d),
      ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+64/(r₀*a) := by
  let c := r₀-M*d
  let f := fun t => ‖spectralLiouvilleResidual (-1) h b eta omega gamma t‖/
    ‖spectralLiouvilleMomentum (-1) h b eta omega gamma t‖
  have hhalf : r₀/2 ≤ c := by dsimp only [c] <;> linarith
  have hc : c < r₀ := by dsimp only [c] <;> nlinarith
  have hFE (t : ℝ) (ht : t ∈ Icc a c) :
      0<(-1)*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      (ha.trans_le ht.1) hr₀ (ht.2.trans_lt hc)
    rw [hz] at hh
    linarith
  have hf : ContinuousOn f (Icc a c) :=
    (spectralLiouvilleResidual_continuousOn (-1) h b eta omega gamma a c
      (by norm_num) ha hFE).2
  have hiL : IntervalIntegrable f volume a (r₀/2) :=
    (hf.mono (Icc_subset_Icc le_rfl hhalf)).intervalIntegrable_of_Icc hahalf
  have hiR : IntervalIntegrable f volume (r₀/2) c :=
    (hf.mono (Icc_subset_Icc hahalf le_rfl)).intervalIntegrable_of_Icc hhalf
  have hnear := spectralTurning_complex_negative_integral h b eta omega gamma r₀ d M (r₀/2)
    heta hr₀ hd hM le_rfl hhalf hz hscale
  have hfar := spectralTurning_forbidden_far_integral h b eta omega gamma r₀ a (r₀/2)
    heta hr₀ ha hahalf le_rfl hz
  calc
    _ = (∫ t in a..(r₀/2), f t)+(∫ t in (r₀/2)..c, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    _ ≤ 64/(r₀*a)+(5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))) :=
      add_le_add hfar hnear
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningConeError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The error threshold for the forbidden WKB cone follows from the actual
residual integral and action, with the fixed cutoff chosen first. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_eventual_relative_error
    (eps : ℝ) (heps : 0 < eps) (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (R : ℝ) (hR : 0 < R)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1) :
    ∀ᶠ M : ℝ in atTop, 32 ≤ M ∧ ∀ᶠ n in atTop,
      let J := ∫ t in R..(r₀ n-M*d n), (25/4 : ℝ)*
        ‖spectralLiouvilleResidual (-1) h (b n) (eta n) (omega n) (gamma n) t‖/
          ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t‖
      let H := (∫ t in R..(r₀ n-M*d n),
        spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t).re
      (25/4 : ℝ)*Real.exp J*J+(25/8)*Real.exp (-2*H) ≤ eps := by
  let A : ℝ := 25/4
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩))
  have hj := spectralTurningCutoffError_tendsto.const_mul A
  have hbase : Tendsto (fun M => A*Real.exp (A*spectralTurningCutoffError M)*
      (A*spectralTurningCutoffError M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,Real.exp_zero,mul_one,mul_assoc] using
      (((Real.continuous_exp.tendsto (A*0)).comp hj).mul hj).const_mul A
  filter_upwards [eventually_ge_atTop (32 : ℝ),
    hbase.eventually (gt_mem_nhds heps)] with M hM hbaseM
  refine ⟨hM,?_⟩
  have hMp : 0 < M := by linarith
  let Jb := fun n => A*spectralTurningNegativeError M R (r₀ n) (d n)
  let H := fun n => (∫ t in R..(r₀ n-M*d n),
    spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t).re
  have hJb : Tendsto Jb atTop (𝓝 (A*spectralTurningCutoffError M)) :=
    (spectralTurningNegativeError_tendsto M R r₀ d hr₀ hd).const_mul A
  have hH : Tendsto H atTop atTop :=
    spectralTurning_forbidden_action_tendsto h b eta omega gamma r₀ d R M hR hMp hr₀ hdata
  have he : Tendsto (fun n => Real.exp (-2*H n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hH.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have htotal : Tendsto (fun n => A*Real.exp (Jb n)*Jb n+(25/8)*Real.exp (-2*H n)) atTop
      (𝓝 (A*Real.exp (A*spectralTurningCutoffError M)*(A*spectralTurningCutoffError M))) := by
    simpa only [Function.comp_def,mul_zero,add_zero,mul_assoc] using
      ((((Real.continuous_exp.tendsto _).comp hJb).mul hJb).const_mul A).add
        (he.const_mul (25/8 : ℝ))
  filter_upwards [hdata,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hr₀.eventually (eventually_ge_atTop (max (2*R) (2*M))),
    htotal.eventually (gt_mem_nhds hbaseM)] with n hn hdn hrn htn
  rcases hn with ⟨hrp,hdn0,heta,hz,hsc⟩
  have hdp : 0 < d n := by
    apply lt_of_le_of_ne hdn0
    intro he
    rw [← he] at hsc
    norm_num at hsc
  have hRhalf : R ≤ r₀ n/2 := by linarith [le_trans (le_max_left (2*R) (2*M)) hrn]
  have hMd : M*d n ≤ r₀ n/2 := by nlinarith [le_trans (le_max_right (2*R) (2*M)) hrn]
  let J := ∫ t in R..(r₀ n-M*d n), A*
    ‖spectralLiouvilleResidual (-1) h (b n) (eta n) (omega n) (gamma n) t‖/
      ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t‖
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith)
    (fun t _ => by dsimp only [A] <;> positivity)
  have hJeq : J = A*(∫ t in R..(r₀ n-M*d n),
      ‖spectralLiouvilleResidual (-1) h (b n) (eta n) (omega n) (gamma n) t‖/
        ‖spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hJle : J ≤ Jb n := by
    rw [hJeq]
    exact mul_le_mul_of_nonneg_left
      (spectralTurning_outer_negative_error h (b n) (eta n) (omega n) (gamma n)
        (r₀ n) (d n) M R heta hrp hdp hMp hR hRhalf hMd hz hsc) (by norm_num)
  change A*Real.exp J*J+(25/8)*Real.exp (-2*H n) ≤ eps
  apply le_trans _ htn.le
  gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDerivativeSmall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The cutoff M ≥ 32 makes the momentum derivative small on both near-turning
outer intervals. No solution estimate is assumed. -/

namespace DefocusingNLS

theorem spectralWKB_scaled_slope_small (d M p g : ℝ)
    (hd : 0<d) (hp : 0<p) (hg : 0≤g) (hM : 32≤M)
    (hscale : g*d^3=1) (hlow : (g/8)*(M*d)≤p^2) :
    8*g≤p^3 := by
  have hm := mul_le_mul_of_nonneg_left hM (show 0≤g*d/8 by positivity)
  have hl : 4*g*d≤p^2 := by nlinarith
  have hpd2 : 4≤(p*d)^2 := by
    have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg d)
    calc
      _ = 4*(g*d^3) := by rw [hscale]; norm_num
      _ ≤ p^2*d^2 := by nlinarith [hh]
      _ = (p*d)^2 := (mul_pow p d 2).symm
  have hpd : 2≤p*d := by nlinarith [mul_pos hp hd]
  have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) hpd 3
  calc
    _ ≤ g*(p*d)^3 := by nlinarith [mul_le_mul_of_nonneg_left hcube hg]
    _ = p^3*(g*d^3) := by ring
    _ = p^3 := by rw [hscale,mul_one]

theorem spectralTurning_near_derivative_small
    (sign h b eta omega gamma r₀ d M r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 32≤M)
    (hr : r₀/2 ≤ r) (hr' : r≤2*r₀) (hdist : M*d≤|r-r₀|)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let g := spectralLiouvilleSlope eta r₀
  let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
  have hrp : 0 < r := by linarith
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hlowF : (g/8)*(M*d)≤|F| := by
    rcases le_total r₀ r with hrr | hrr
    · have hh := (spectralTurningFrequency_growth h b eta omega r₀ r heta hr₀ hrr hr' hz).1
      have hdist' : M*d ≤ r-r₀ := by simpa only [abs_of_nonneg (sub_nonneg.2 hrr)] using hdist
      exact (mul_le_mul_of_nonneg_left hdist' (by positivity)).trans (hh.trans (le_abs_self _))
    · have hh := (spectralTurning_forbidden_growth h b eta omega r₀ r heta hr₀ hr hrr hz).1
      have hdist' : M*d ≤ r₀-r := by
        have he : |r-r₀|=r₀-r := by rw [abs_of_nonpos (sub_nonpos.2 hrr)]; ring
        simpa only [he] using hdist
      exact (mul_le_mul_of_nonneg_left hdist' (by positivity)).trans (hh.trans (neg_le_abs _))
  have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
  have hlow : (g/8)*(M*d)≤p^2 := hlowF.trans (by
    rw [hn]
    exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs)
  have hp : 0<p := by
    have hpos : 0<(g/8)*(M*d) := mul_pos (div_pos hg (by norm_num)) hMd
    have hn0 : 0≤p := norm_nonneg _
    nlinarith
  have hsmall := spectralWKB_scaled_slope_small d M p g hd hp hg.le hM hscale hlow
  have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hnear := (spectralLiouvilleSlope_near eta r₀ r heta hr₀ hr hr').2
  rw [abs_of_nonneg hgr]
  exact hnear.trans (hsmall.trans (by nlinarith [pow_nonneg hp.le 3]))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual momentum satisfies the WKB small-derivative condition throughout
both outer intervals, with explicit cutoffs on the radius and Airy scale. -/

namespace DefocusingNLS

theorem spectralWKB_radial_slope_small (r p g : ℝ) (hr : 0 < r)
    (hprod : 2 ≤ r*p) (hbound : g≤4*p^2/r) : g≤2*p^3 := by
  apply hbound.trans
  apply (div_le_iff₀ hr).mpr
  have hh := mul_le_mul_of_nonneg_left hprod (show 0≤2*p^2 by positivity)
  nlinarith

theorem spectralTurning_negative_derivative_small
    (sign h b eta omega gamma r₀ d M R r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 32≤M)
    (hR : 0<R) (hlarge : 16 ≤ r₀*R) (hRr : R ≤ r) (hr : r ≤ r₀-M*d)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hrr : r < r₀ := by linarith
  by_cases hnear : r₀/2 ≤ r
  · apply spectralTurning_near_derivative_small sign h b eta omega gamma r₀ d M r
      hs heta hr₀ hd hM hnear (by linarith) _ hz hscale
    rw [abs_of_neg (sub_neg.2 hrr)]
    linarith
  · let F := homogeneousSpectralLocalizationFrequency h b eta omega r
    let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
    have hfar : r ≤ r₀/2 := le_of_not_ge hnear
    have hrp : 0 < r := hR.trans_le hRr
    obtain ⟨hFlo,hFg⟩ := spectralTurning_forbidden_far h b eta omega r₀ r heta hr₀ hrp hfar hz
    have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
    have habs : |F|≤p^2 := by rw [hn]; exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs
    have hFp : -F≤p^2 := (neg_le_abs F).trans habs
    have hp0 : 0≤p := norm_nonneg _
    have hpr : r₀/8≤p := by nlinarith
    have hprod : 2 ≤ r*p := by
      have hh := mul_le_mul_of_nonneg_left hpr hrp.le
      have hhR := mul_le_mul_of_nonneg_left hRr hr₀.le
      nlinarith
    have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
    rw [abs_of_nonneg hgr]
    exact spectralWKB_radial_slope_small r p _ hrp hprod
      (hFg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFp (by norm_num)) hrp.le))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A single cutoff controls the reflected error at every left endpoint
of a fixed shell. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_eventual_uniform_error
    (eps : ℝ) (heps : 0 < eps) (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ)
    (R B : ℝ) (hR : 0 < R) (hRB : R ≤ B)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1) :
    ∀ᶠ M : ℝ in atTop, 32 ≤ M ∧ ∀ᶠ n in atTop,
      ∀ r ∈ Icc R B,
        spectralLiouvilleConeError h (b n) (eta n) (omega n) (gamma n) r (r₀ n-M*d n) ≤ eps := by
  have hlow := spectralTurning_eventual_relative_error (eps/2) (by positivity)
    h b eta omega gamma r₀ d R hR hr₀ hdata
  have hhigh := spectralTurning_eventual_relative_error (eps/2) (by positivity)
    h b eta omega gamma r₀ d B (hR.trans_le hRB) hr₀ hdata
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩))
  filter_upwards [hlow,hhigh] with M hMl hMh
  refine ⟨hMl.1,?_⟩
  filter_upwards [hMl.2,hMh.2,hdata,
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hr₀.eventually (eventually_ge_atTop (B+M+1))] with n hln hhn hdn hds hrn
  have hdp : 0 < d n := by
    apply lt_of_le_of_ne hdn.2.1
    intro he
    have hx := hdn.2.2.2.2
    rw [← he] at hx
    norm_num at hx
  have hMp : 0 < M := by linarith [hMl.1]
  have hBc : B ≤ r₀ n-M*d n := by nlinarith
  have hF : ∀ t ∈ Icc R (r₀ n-M*d n),
      0 < (-1)*homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) t := by
    intro t ht
    have hlt : t < r₀ n := by nlinarith [ht.2]
    have hm := homogeneousSpectralLocalizationFrequency_strictMono h (b n) (eta n) (omega n)
      hdn.2.2.1 (hR.trans_le ht.1) hdn.1 hlt
    rw [hdn.2.2.2.1] at hm
    linarith
  have hh := spectralLiouvilleConeError_uniform h (b n) (eta n) (omega n) (gamma n)
    R B (r₀ n-M*d n) (eps/2) hR hRB hBc hF hln hhn
  rw [show 2*(eps/2) = eps by ring] at hh
  exact hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing reflected cone and growing value bound hold uniformly
as the left endpoint varies on a fixed shell. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_outgoing_uniform_relative_bounds_oai
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R B : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hRB : R ≤ B) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (q : ℕ → ℝ → ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ᶠ n in atTop, Continuous (q n) ∧
        q n (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        spectralScalarFlux (q n (E n)) = h ∧
        ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+Complex.I*(gamma n : ℂ))
          (q n t)) t) ∧
      ∀ eps : ℝ, 0 < eps → ∃ M : ℝ, 32 ≤ M ∧ ∀ᶠ n in atTop, ∀ r ∈ Icc R B,
        let p := spectralLiouvilleMomentum (-1) h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) r
        ((q (φ n) r).1 ≠ 0 ∧
          ‖(q (φ n) r).2+(p-(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) r : ℂ)/
            (4*p^2))*(q (φ n) r).1‖ ≤ eps*‖p‖*‖(q (φ n) r).1‖) ∧
        (1/16 : ℝ)*Real.exp ((∫ t in r..(r₀ (φ n)-M*d (φ n)),
          spectralLiouvilleMomentum (-1) h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
            (omega (φ n)) (gamma (φ n)) t).re)*
          spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum (-1) h (b (φ n))
            ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (gamma (φ n))
            (r₀ (φ n)-M*d (φ n))‖) (q (φ n) (r₀ (φ n)-M*d (φ n))) ≤
          Real.sqrt ‖p‖*‖(q (φ n) r).1‖ := by
  obtain ⟨q,φ,hφ,hq,hmargin⟩ := spectralTurning_outgoing_growing_connection
    ell h b omega gamma r₀ d E R hh hR hr₀ hdata
  refine ⟨q,φ,hφ,hq,?_⟩
  intro eps heps
  let eta := fun n => (ell (φ n) : ℝ)*(ell (φ n)+10)
  have hsample : ∀ᶠ n in atTop, 0 < r₀ (φ n) ∧ 0 ≤ d (φ n) ∧ 0 ≤ eta n ∧
      homogeneousSpectralLocalizationFrequency h (b (φ n)) (eta n) (omega (φ n)) (r₀ (φ n)) = 0 ∧
      spectralLiouvilleSlope (eta n) (r₀ (φ n))*(d (φ n))^3 = 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually hdata] with n hn
    exact ⟨hn.1,hn.2.1,by dsimp only [eta] <;> positivity,
      hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  have hrt := hr₀.comp hφ.tendsto_atTop
  have hd := spectralTurningScale_tendsto eta (fun n => r₀ (φ n)) (fun n => d (φ n)) hrt
    (hsample.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩))
  have herr := spectralTurning_eventual_uniform_error (min (1/16) (eps/40))
    (lt_min (by norm_num) (by positivity)) h (fun n => b (φ n)) eta
    (fun n => omega (φ n)) (fun n => gamma (φ n)) (fun n => r₀ (φ n))
    (fun n => d (φ n)) R B hR hRB hrt hsample
  obtain ⟨M,hMm,hMe⟩ := (hmargin.and herr).exists
  have hM : 32 ≤ M := hMe.1
  have hMp : 0 < M := by linarith
  refine ⟨M,hM,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hq,hφ.tendsto_atTop.eventually hdata,
    hsample,hMm,hMe.2,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hrt.eventually (eventually_ge_atTop (max (16/R) (max (2*B) (2*M))))]
    with n hqn hdn hsn hmn hen hsmalln hlarge
  dsimp only [Function.comp_def] at hlarge
  let c := r₀ (φ n)-M*d (φ n)
  have hdp : 0 < d (φ n) := by
    apply lt_of_le_of_ne hsn.2.1
    intro he
    have hs := hsn.2.2.2.2
    rw [← he] at hs
    norm_num at hs
  have hRM := (le_max_right (16/R) (max (2*B) (2*M))).trans hlarge
  have hBhalf : B ≤ r₀ (φ n)/2 := by linarith [le_trans (le_max_left (2*B) (2*M)) hRM]
  have hMd : M*d (φ n) ≤ r₀ (φ n)/2 := by nlinarith [le_trans (le_max_right (2*B) (2*M)) hRM]
  have hprod : 16 ≤ r₀ (φ n)*R := by
    have hl := mul_le_mul_of_nonneg_right ((le_max_left (16/R) (max (2*B) (2*M))).trans hlarge) hR.le
    have he : (16/R)*R = 16 := by field_simp
    rwa [he] at hl
  have hBc : B ≤ c := by dsimp only [c] <;> linarith
  have hRc : R ≤ c := hRB.trans hBc
  have hct : c < r₀ (φ n) := by dsimp only [c] <;> nlinarith
  have hcE : c ≤ E (φ n) := hct.le.trans (by linarith [hdn.2.2.2.2.2.1])
  have hF (t : ℝ) (ht : t ∈ Icc R c) :
      0 < (-1)*homogeneousSpectralLocalizationFrequency h (b (φ n)) (eta n) (omega (φ n)) t := by
    have hf := homogeneousSpectralLocalizationFrequency_strictMono h (b (φ n)) (eta n) (omega (φ n))
      hsn.2.2.1 (hR.trans_le ht.1) hsn.1 (ht.2.trans_lt hct)
    rw [hsn.2.2.2.1] at hf
    linarith
  have hVp : ContinuousOn (fun t =>
      (homogeneousSpectralLocalizationFrequency h (b (φ n)) (eta n) (omega (φ n)) t : ℂ)+
        Complex.I*(gamma (φ n) : ℂ)) (Icc c (E (φ n))) :=
    (Complex.continuous_ofReal.comp_continuousOn (fun t ht =>
      (homogeneousSpectralLocalizationFrequency_hasDerivAt h (b (φ n)) (eta n) (omega (φ n)) t
        (hR.trans_le (hRc.trans ht.1))).continuousAt.continuousWithinAt)).add continuousOn_const
  have hqE : q (φ n) (E (φ n)) ≠ 0 := by
    intro he
    have hf := hqn.2.2.1
    rw [he] at hf
    have hz : spectralScalarFlux (0 : ℂ × ℂ) = 0 := by simp [spectralScalarFlux]
    rw [hz] at hf
    nlinarith [hh]
  have hqc : q (φ n) c ≠ 0 := spectralScalar_ne_zero_of_right c (E (φ n)) hcE _ hVp _
    hqn.1.continuousOn (fun t ht => hqn.2.2.2 t ⟨hRc.trans ht.1.le,ht.2.le⟩) hqE
  have hk : 0 < Real.sqrt ‖spectralLiouvilleMomentum (-1) h (b (φ n)) (eta n)
      (omega (φ n)) (gamma (φ n)) c‖ :=
    spectralLiouville_norm_weight_pos (-1) h (b (φ n)) (eta n) (omega (φ n)) (gamma (φ n)) c
      (by norm_num) (by intro he; have hf := hF c ⟨hRc,le_rfl⟩; rw [he,mul_zero] at hf; linarith)
  have hN : 0 < spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum (-1) h (b (φ n))
      (eta n) (omega (φ n)) (gamma (φ n)) c‖) (q (φ n) c) := by
    by_contra hbad
    have hz := le_antisymm (le_of_not_gt hbad) (spectralShellNorm_nonneg _ hk.le _)
    exact hqc ((spectralShellNorm_eq_zero _ hk _).mp hz)
  intro r hr
  have hrc : r ≤ c := hr.2.trans hBc
  apply spectralLiouville_reflected_relative_bounds eps heps h (b (φ n)) (eta n) (omega (φ n)) (gamma (φ n)) r c
    (hR.trans_le hr.1) hrc (fun t ht => hF t ⟨hr.1.trans ht.1,ht.2⟩)
    (fun t ht => spectralTurning_negative_derivative_small (-1) h (b (φ n)) (eta n)
      (omega (φ n)) (gamma (φ n)) (r₀ (φ n)) (d (φ n)) M R t (by norm_num)
      hsn.2.2.1 hsn.1 hdp hM hR hprod (hr.1.trans ht.1) ht.2 hsn.2.2.2.1 hsn.2.2.2.2)
    (q (φ n)) hqn.1.continuousOn
    (fun t ht => hqn.2.2.2 t ⟨hr.1.trans ht.1.le,ht.2.le.trans hcE⟩) hN
  · simpa only [eta, c, div_eq_mul_inv, mul_comm, one_mul] using hmn
  · exact hen r hr

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralTurning_outgoing_uniform_relative_bounds_oai := @OAI.DefocusingNLS.spectralTurning_outgoing_uniform_relative_bounds_oai
