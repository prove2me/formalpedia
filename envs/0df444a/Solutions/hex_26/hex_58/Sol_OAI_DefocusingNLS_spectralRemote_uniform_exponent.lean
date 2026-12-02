-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralRemote_uniform_exponent
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:33:25.403874+00:00
-- url     : https://prove2.me/submissions/8b68e17b-67b5-467e-83e4-38df9e94bf79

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
import Definitions.hex_2b.hex_11.Def_OAIQ533NLSB001
import Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002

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

namespace HasLogJetBound

variable {σ τ : ℝ} {f g : ℝ → A}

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

end HasLogJetBound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

namespace HasUniformLogJetBound
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : ℕ → ℝ} {sigma tau : ℝ} {f g : ℕ → ℝ → A}

theorem mono (hf : HasUniformLogJetBound L sigma f) (hL : Tendsto L atTop atTop)
    (hst : sigma ≤ tau) : HasUniformLogJetBound L tau f := by
  refine ⟨hf.smooth,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hL.eventually (eventually_ge_atTop (0 : ℝ))] with n hn hLn
  intro t ht
  exact (hn t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (hLn.trans ht.le))) hC)

theorem eventually_small (hf : HasUniformLogJetBound L sigma f)
    (hL : Tendsto L atTop atTop) (hsigma : sigma < 0) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖f n t‖ < eps := by
  obtain ⟨C,hC,hb⟩ := hf.bound 0
  have he : Tendsto (fun n => C*Real.exp (sigma*L n)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hsigma).2 hL)
    simpa only [mul_zero,Function.comp_def] using hh.const_mul C
  filter_upwards [hb,he.eventually (gt_mem_nhds heps)] with n hn hsmall
  intro t ht
  have ht' : ‖f n t‖ ≤ C*Real.exp (sigma*L n) := by
    simpa only [iteratedDeriv_zero] using (hn t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht.le hsigma.le)) hC)
  exact ht'.trans_lt hsmall

theorem deriv (hf : HasUniformLogJetBound L sigma f) :
    HasUniformLogJetBound L sigma (fun n => deriv (f n)) := by
  refine ⟨hf.smooth.mono (fun _ hn => hn.deriv_of_isOpen isOpen_Ioi (by simp)),?_⟩
  intro k
  simpa only [← iteratedDeriv_succ'] using hf.bound (k+1)

theorem add (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L sigma g) :
    HasUniformLogJetBound L sigma (fun n t => f n t+g n t) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with n hfn hgn
    exact hfn.add hgn
  · intro k
    obtain ⟨C,hC,hb⟩ := hf.bound k
    obtain ⟨D,hD,hd⟩ := hg.bound k
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    filter_upwards [hb,hd,hf.smooth,hg.smooth] with n hn hn' hfn hgn
    intro t ht
    have hft := (hfn t ht).contDiffAt (Ioi_mem_nhds ht)
    have hgt := (hgn t ht).contDiffAt (Ioi_mem_nhds ht)
    rw [iteratedDeriv_fun_add (hft.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hgt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    exact (norm_add_le _ _).trans ((add_le_add (hn t ht) (hn' t ht)).trans_eq (by ring))

theorem neg (hf : HasUniformLogJetBound L sigma f) :
    HasUniformLogJetBound L sigma (fun n t => -f n t) := by
  refine ⟨hf.smooth.mono (fun _ hn => hn.neg),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  exact ⟨C,hC,by simpa only [iteratedDeriv_fun_neg,norm_neg] using hb⟩

theorem sub (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L sigma g) :
    HasUniformLogJetBound L sigma (fun n t => f n t-g n t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Products and linear maps preserve the uniform symbol bounds needed by
the finite remote block reduction. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
namespace HasUniformLogJetBound

variable {L : ℕ → ℝ}

theorem of_single {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {sigma : ℝ} {f : ℝ → A} (hf : HasLogJetBound sigma f)
    (hL : Tendsto L atTop atTop) : HasUniformLogJetBound L sigma (fun _ => f) := by
  obtain ⟨T,hT⟩ := hf.smooth
  refine ⟨?_,?_⟩
  · filter_upwards [hL.eventually (eventually_ge_atTop T)] with n hn
    exact hT.mono (Ioi_subset_Ioi hn)
  · intro k
    obtain ⟨C,hC,hb⟩ := hf.bound k
    obtain ⟨S,hS⟩ := eventually_atTop.mp hb
    refine ⟨C,hC,?_⟩
    filter_upwards [hL.eventually (eventually_ge_atTop S)] with n hn
    intro t ht
    exact hS t (hn.trans ht.le)

theorem eventually_congr {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {sigma : ℝ} {f g : ℕ → ℝ → A} (hf : HasUniformLogJetBound L sigma f)
    (hfg : ∀ᶠ n in atTop, EqOn (f n) (g n) (Ioi (L n))) :
    HasUniformLogJetBound L sigma g := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hfg] with n hn he
    exact hn.congr (fun t ht => (he ht).symm)
  · intro k
    obtain ⟨C,hC,hb⟩ := hf.bound k
    refine ⟨C,hC,?_⟩
    filter_upwards [hb,hfg] with n hn he
    intro t ht
    rw [← he.iteratedDeriv_of_isOpen isOpen_Ioi k ht]
    exact hn t ht

theorem map {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {sigma : ℝ} {f : ℕ → ℝ → A}
    (hf : HasUniformLogJetBound L sigma f) (T : A →L[ℝ] B) :
    HasUniformLogJetBound L sigma (fun n t => T (f n t)) := by
  refine ⟨hf.smooth.mono (fun _ hn => T.contDiff.comp_contDiffOn hn),?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := hf.bound k
  refine ⟨‖T‖*C,by positivity,?_⟩
  filter_upwards [hb,hf.smooth] with n hn hs
  intro t ht
  have hft := (hs t ht).contDiffAt (Ioi_mem_nhds ht)
  have hh := T.norm_iteratedFDeriv_comp_left hft (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Function.comp_def] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hn t ht) (norm_nonneg _)).trans_eq (by ring))

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {sigma tau : ℝ} {f g : ℕ → ℝ → R}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L tau g) :
    HasUniformLogJetBound L (sigma+tau) (fun n t => f n t*g n t) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hg.smooth] with n hn hn'
    exact hn.mul hn'
  · intro k
    choose C hC hb using hf.bound
    choose D hD hd using hg.bound
    let A := ∑ i ∈ Finset.range (k+1), ‖(k.choose i : R)‖*C i*D (k-i)
    have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (hC i)) (hD (k-i)))
    refine ⟨A,hA,?_⟩
    have hfb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv i (f n) t‖ ≤ C i*Real.exp (sigma*t) :=
      (eventually_all_finset _).mpr (fun i _ => hb i)
    have hgb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv (k-i) (g n) t‖ ≤ D (k-i)*Real.exp (tau*t) :=
      (eventually_all_finset _).mpr (fun i _ => hd (k-i))
    filter_upwards [hfb,hgb,hf.smooth,hg.smooth] with n hn hn' hfn hgn
    intro t ht
    rw [iteratedDeriv_fun_mul
      (((hfn t ht).contDiffAt (Ioi_mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (((hgn t ht).contDiffAt (Ioi_mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1),
          (‖(k.choose i : R)‖*C i*D (k-i))*Real.exp ((sigma+tau)*t) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul (hn i hi t ht) (hn' i hi t ht) (norm_nonneg _)
            (mul_nonneg (hC i) (Real.exp_pos _).le)) (norm_nonneg (k.choose i : R))
        apply ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
        convert hh using 1
        · ring
        · rw [add_mul,Real.exp_add]
          ring
      _ = A*Real.exp ((sigma+tau)*t) := by rw [← Finset.sum_mul]

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolBilinear
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbol bounds for the varying Sylvester operator. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
namespace HasUniformLogJetBound

variable {L : ℕ → ℝ}

theorem zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (sigma : ℝ) :
    HasUniformLogJetBound L sigma (fun _ _ => (0 : A)) := by
  refine ⟨Eventually.of_forall (fun _ => contDiffOn_const),?_⟩
  intro k
  exact ⟨0,le_rfl,Eventually.of_forall (fun _ t _ => by simp)⟩

theorem norm_jet_within {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (v : ℝ → D) {b t : ℝ} (hs : ContDiffOn ℝ ∞ v (Ioi b)) (ht : t ∈ Ioi b) (i : ℕ) :
    ‖iteratedFDerivWithin ℝ i v (Ioi b) t‖ = ‖iteratedDeriv i v t‖ := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioi.uniqueDiffOn
    (((hs t ht).contDiffAt (Ioi_mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]

theorem bilinear {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {sigma tau : ℝ} {f : ℕ → ℝ → A} {g : ℕ → ℝ → B}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L tau g)
    (T : A →L[ℝ] B →L[ℝ] C) :
    HasUniformLogJetBound L (sigma+tau) (fun n t => T (f n t) (g n t)) := by
  have hsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (fun t => T (f n t) (g n t)) (Ioi (L n)) := by
    filter_upwards [hf.smooth,hg.smooth] with n hn hn'
    exact T.isBoundedBilinearMap.contDiff.comp_contDiffOn (hn.prodMk hn')
  refine ⟨hsm,?_⟩
  intro k
  choose U hU hu using hf.bound
  choose V hV hv using hg.bound
  let K := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*U i*V (k-i)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hU i)) (hV (k-i)))
  refine ⟨‖T‖*K,mul_nonneg (norm_nonneg T) hK,?_⟩
  have hfb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
      ‖iteratedDeriv i (f n) t‖ ≤ U i*Real.exp (sigma*t) :=
    (eventually_all_finset _).mpr (fun i _ => hu i)
  have hgb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
      ‖iteratedDeriv (k-i) (g n) t‖ ≤ V (k-i)*Real.exp (tau*t) :=
    (eventually_all_finset _).mpr (fun i _ => hv (k-i))
  filter_upwards [hfb,hgb,hf.smooth,hg.smooth,hsm] with n hn hn' hfn hgn htn
  intro t ht
  have hh := T.norm_iteratedFDerivWithin_le_of_bilinear hfn hgn
    isOpen_Ioi.uniqueDiffOn ht (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
  rw [norm_jet_within _ htn ht k] at hh
  simp_rw [norm_jet_within _ hfn ht,norm_jet_within _ hgn ht] at hh
  apply hh.trans
  calc
    _ ≤ ‖T‖ * ∑ i ∈ Finset.range (k+1),
        ((k.choose i : ℝ)*U i*V (k-i))*Real.exp ((sigma+tau)*t) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
      apply Finset.sum_le_sum
      intro i hi
      have hb := mul_le_mul_of_nonneg_left
        (mul_le_mul (hn i hi t ht) (hn' i hi t ht) (norm_nonneg _)
          (mul_nonneg (hU i) (Real.exp_pos _).le)) (Nat.cast_nonneg (k.choose i) : (0 : ℝ) ≤ _)
      convert hb using 1 <;> first | (with_reducible_and_instances rfl) | ((try rw [add_mul,Real.exp_add]) <;> ring)
    _ = (‖T‖*K)*Real.exp ((sigma+tau)*t) := by rw [← Finset.sum_mul]; ring

theorem apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {sigma tau : ℝ} {f : ℕ → ℝ → (A →L[ℝ] B)} {g : ℕ → ℝ → A}
    (hf : HasUniformLogJetBound L sigma f) (hg : HasUniformLogJetBound L tau g) :
    HasUniformLogJetBound L (sigma+tau) (fun n t => f n t (g n t)) := by
  exact hf.bilinear hg (ContinuousLinearMap.id ℝ (A →L[ℝ] B))

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! One exact near-identity reduction step for the four remote coordinates.
The commutator cancels the off-block coefficient before any norm estimate. -/

namespace DefocusingNLS

theorem spectralRemote_near_identity_inverse (S : SpectralRemoteOperator) (hS : ‖S‖ ≤ 1/2) :
    IsUnit (1+S) ∧ ‖Ring.inverse (1+S)‖ ≤ 2 := by
  have hsmall : ‖-S‖ < 1 := by rw [norm_neg]; linarith
  have hunit : IsUnit (1+S) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hsmall
  have hmul := Ring.inverse_mul_cancel (1+S) hunit
  have hid : Ring.inverse (1+S) = 1-Ring.inverse (1+S)*S := by
    rw [mul_add,mul_one] at hmul
    exact eq_sub_of_add_eq hmul
  have hn : ‖Ring.inverse (1+S)‖ ≤ 1+‖Ring.inverse (1+S)‖*‖S‖ := by
    calc
      _ = ‖1-Ring.inverse (1+S)*S‖ := congrArg norm hid
      _ ≤ ‖(1 : SpectralRemoteOperator)‖+‖Ring.inverse (1+S)*S‖ := norm_sub_le _ _
      _ ≤ 1+‖Ring.inverse (1+S)‖*‖S‖ := by
        rw [norm_one]
        exact add_le_add le_rfl (norm_mul_le (Ring.inverse (1+S)) S)
  have hp := mul_le_mul_of_nonneg_left hS (norm_nonneg (Ring.inverse (1+S)))
  exact ⟨hunit,by linarith⟩

theorem spectralRemote_reduction_identity (L B B₀ S dS : SpectralRemoteOperator)
    (hunit : IsUnit (1+S)) (hcomm : L*S-S*L = B₀-B) :
    spectralRemoteReducedRemainder L B B₀ S dS =
      Ring.inverse (1+S)*(B*S-S*B₀-dS) := by
  have he : (L+B)*(1+S)-dS = (1+S)*(L+B₀)+(B*S-S*B₀-dS) := by
    simp only [add_mul,mul_add,one_mul,mul_one]
    rw [eq_add_of_sub_eq hcomm]
    abel
  rw [spectralRemoteReducedRemainder,he,mul_add,Ring.inverse_mul_cancel_left _ _ hunit]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteInverseJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed-order bounds for inversion of the remote changes of variables.
The same constant works for every path whose jets obey the stated bounds. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemoteInverseMap_smooth :
    ContDiffOn ℝ ∞ spectralRemoteInverseMap (Metric.ball 0 1) := by
  intro S hS
  have hs : ‖S‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hS
  have hneg : ‖-S‖ < 1 := by simpa only [norm_neg] using hs
  have hu : IsUnit (1+S) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : SpectralRemoteOperator → SpectralRemoteOperator) (1+S) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  exact (hi.comp S (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt

theorem spectralRemote_inverse_jet_bound (N : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Set ℝ), IsOpen s →
      ∀ f : ℝ → SpectralRemoteOperator, ContDiffOn ℝ ∞ f s →
      (∀ t ∈ s, ‖f t‖ ≤ 1/2) →
      ∀ t ∈ s, (∀ i : ℕ, i ≤ N → ‖iteratedDeriv i f t‖ ≤ B) →
      ∀ n : ℕ, n ≤ N →
        ‖iteratedDeriv n (fun r => Ring.inverse (1+f r)) t‖ ≤ C := by
  let O : Set SpectralRemoteOperator := Metric.ball 0 1
  let K : Set SpectralRemoteOperator := Metric.closedBall 0 (1/2)
  have hKO : K ⊆ O := by
    intro x hx
    change dist x 0 < 1
    change dist x 0 ≤ 1/2 at hx
    linarith
  have hO : IsOpen O := Metric.isOpen_ball
  have hg := spectralRemoteInverseMap_smooth
  let M : SpectralRemoteOperator → ℝ := fun x => ∑ i ∈ Finset.range (N+1),
    ‖iteratedFDerivWithin ℝ i spectralRemoteInverseMap O x‖
  have hMc : ContinuousOn M O := by
    apply continuousOn_finsetSum
    intro i hi
    exact (hg.continuousOn_iteratedFDerivWithin (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hO.uniqueDiffOn).norm
  obtain ⟨C₀,hC₀⟩ := (isCompact_closedBall (0 : SpectralRemoteOperator) (1/2)).exists_bound_of_continuousOn (hMc.mono hKO)
  let A := max C₀ 0
  let D := max B 1
  let C := ∑ n ∈ Finset.range (N+1), (n.factorial : ℝ)*A*D^n
  have hA : 0 ≤ A := le_max_right _ _
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨C,by dsimp only [C] <;> positivity,?_⟩
  intro s hs f hf hsmall t ht hjets n hn
  have hft : f t ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hsmall t ht
  have hmap : MapsTo f s O := fun r hr => hKO (by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hsmall r hr)
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i spectralRemoteInverseMap O (f t)‖ ≤ A := by
    have hb : ‖iteratedFDerivWithin ℝ i spectralRemoteInverseMap O (f t)‖ ≤ M (f t) :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j spectralRemoteInverseMap O (f t)‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hn)))
    exact hb.trans ((le_abs_self _).trans ((hC₀ (f t) hft).trans (le_max_left _ _)))
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s t‖ ≤ D^i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
      (((hf t ht).contDiffAt (hs.mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) ht,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hjets i (hin.trans hn)).trans ((le_max_left B 1).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  have hc := norm_iteratedFDerivWithin_comp_le hg hf (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)
    hO.uniqueDiffOn hs.uniqueDiffOn hmap ht houter hinner
  have hcomp : ContDiffAt ℝ n (spectralRemoteInverseMap ∘ f) t :=
    (((hg.comp hf hmap) t ht).contDiffAt (hs.mem_nhds ht)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hcomp ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hc
  apply hc.trans
  exact Finset.single_le_sum (f := fun j => (j.factorial : ℝ)*A*D^j) (fun j _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inversion of a decaying near-identity change preserves uniform symbol
bounds. Consequently an exact block cancellation improves every fixed jet
by the same two powers. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_uniform_inverse {L : ℕ → ℝ} {sigma : ℝ}
    {S : ℕ → ℝ → SpectralRemoteOperator} (hL : Tendsto L atTop atTop)
    (hsigma : sigma < 0) (hS : HasUniformLogJetBound L sigma S) :
    HasUniformLogJetBound L 0 (fun n t => Ring.inverse (1+S n t)) := by
  have hsmall := hS.eventually_small hL hsigma (1/2) (by norm_num)
  have hS0 := hS.mono hL hsigma.le
  have hsm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖S n t‖ ≤ 1/2 :=
    hsmall.mono (fun _ hn t ht => (hn t ht).le)
  refine ⟨?_,?_⟩
  · filter_upwards [hS.smooth,hsmall] with n hn hsn
    exact spectralRemoteInverseMap_smooth.comp hn (by
      intro t ht
      change dist (S n t) 0 < 1
      rw [dist_zero_right]
      exact (hsn t ht).trans (by norm_num))
  · intro k
    choose C hC hb using hS0.bound
    let B := ∑ i ∈ Finset.range (k+1), C i
    obtain ⟨D,hD,hd⟩ := spectralRemote_inverse_jet_bound k B
    refine ⟨D,hD,?_⟩
    have hfb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv i (S n) t‖ ≤ C i := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using
        ((eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => hb i))
    filter_upwards [hfb,hS.smooth,hsm] with n hn hsn hsmalln
    intro t ht
    have hj (i : ℕ) (hi : i ≤ k) : ‖iteratedDeriv i (S n) t‖ ≤ B :=
      (hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) t ht).trans
        (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    simpa only [zero_mul,Real.exp_zero,mul_one] using
      hd (Ioi (L n)) isOpen_Ioi (S n) hsn hsmalln t ht hj k le_rfl

theorem spectralRemote_uniform_reduction {L : ℕ → ℝ} {sigma : ℝ}
    (hL : Tendsto L atTop atTop) (hsigma : sigma < 0)
    (Lambda B B₀ S : ℕ → ℝ → SpectralRemoteOperator)
    (hB : HasUniformLogJetBound L 0 B) (hB₀ : HasUniformLogJetBound L 0 B₀)
    (hS : HasUniformLogJetBound L sigma S)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
      Lambda n t*S n t-S n t*Lambda n t = B₀ n t-B n t) :
    HasUniformLogJetBound L sigma (fun n t =>
      spectralRemoteReducedRemainder (Lambda n t) (B n t) (B₀ n t) (S n t) (deriv (S n) t)) := by
  have hInv := spectralRemote_uniform_inverse hL hsigma hS
  have hBS : HasUniformLogJetBound L sigma (fun n t => B n t*S n t) := by
    simpa only [zero_add] using hB.mul hS
  have hSB : HasUniformLogJetBound L sigma (fun n t => S n t*B₀ n t) := by
    simpa only [add_zero] using hS.mul hB₀
  have hprod : HasUniformLogJetBound L sigma (fun n t =>
      Ring.inverse (1+S n t)*(B n t*S n t-S n t*B₀ n t-deriv (S n) t)) := by
    simpa only [zero_add] using hInv.mul ((hBS.sub hSB).sub hS.deriv)
  apply hprod.eventually_congr
  filter_upwards [hcomm,hS.eventually_small hL hsigma (1/2) (by norm_num)] with n hn hsn
  intro t ht
  exact (spectralRemote_reduction_identity _ _ _ _ _
    (spectralRemote_near_identity_inverse (S n t) (hsn t ht).le).1 (hn t ht)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteFiniteReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite remote block reduction. Every iteration gains two powers, with
uniform bounds for all fixed logarithmic derivatives. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_finite_reduction
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X)
    (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    let d := spectralRemoteReductionData Lambda B P K m
    HasUniformLogJetBound L 0 d.1 ∧
      HasUniformLogJetBound L (-2*(m : ℝ)) d.2 ∧
      (∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), P (d.1 n t) = d.1 n t) := by
  induction m with
  | zero =>
      refine ⟨HasUniformLogJetBound.zero 0,?_,?_⟩
      · simpa [spectralRemoteReductionData] using hB
      · exact Eventually.of_forall (fun _ _ _ => map_zero P)
  | succ m ih =>
      obtain ⟨hA,hR,hblock⟩ := ih
      let A := (spectralRemoteReductionData Lambda B P K m).1
      let R := (spectralRemoteReductionData Lambda B P K m).2
      let S := fun n t => K n t (R n t)
      let A' := fun n t => A n t+P (R n t)
      let B' := fun n t => A n t+R n t
      let R' := fun n t => spectralRemoteReducedRemainder
        (Lambda n t) (B' n t) (A' n t) (S n t) (deriv (S n) t)
      change HasUniformLogJetBound L 0 A' ∧
        HasUniformLogJetBound L (-2*(↑(m+1))) R' ∧ _
      have hneg : (-2 : ℝ)+(-2*(m : ℝ)) < 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hS : HasUniformLogJetBound L (-2+(-2*(m : ℝ))) S := hK.apply hR
      have hR0 := hR.mono hL (by nlinarith [Nat.cast_nonneg (α := ℝ) m] : -2*(m : ℝ) ≤ 0)
      have hA' : HasUniformLogJetBound L 0 A' := hA.add (hR0.map P)
      have hB' : HasUniformLogJetBound L 0 B' := hA.add hR0
      have hc : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n),
          Lambda n t*S n t-S n t*Lambda n t = A' n t-B' n t := by
        filter_upwards [hcomm] with n hn
        intro t ht
        dsimp only [S,A',B']
        rw [hn t ht]
        abel
      refine ⟨hA',?_,?_⟩
      · have he : (-2 : ℝ)+(-2*(m : ℝ)) = -2*((m+1 : ℕ) : ℝ) := by
          push_cast <;> ring
        rw [← he]
        exact spectralRemote_uniform_reduction hL hneg Lambda B' A' S hB' hA' hS hc
      · filter_upwards [hblock] with n hn
        intro t ht
        change P (A n t+P (R n t)) = A n t+P (R n t)
        rw [map_add,hP,hn t ht]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The four-coordinate off-block Sylvester equation. The outgoing two-plane
is kept intact, so no separation is required between its two eigenvalues. -/

namespace DefocusingNLS

theorem spectralRemote_sylvester (r : ℝ) (hr : r ≠ 0)
    (lambda : SpectralRemoteIndex → ℂ) (B : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ)
    (hgap : ∀ i j, spectralRemoteBlock i ≠ spectralRemoteBlock j → lambda i ≠ lambda j) :
    Matrix.diagonal (fun i => (r : ℂ)^2*lambda i)*spectralRemoteOffChange r lambda B-
      spectralRemoteOffChange r lambda B*Matrix.diagonal (fun i => (r : ℂ)^2*lambda i) =
        spectralRemoteBlockPart B-B := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hij : spectralRemoteBlock i = spectralRemoteBlock j
  · simp only [spectralRemoteOffChange,spectralRemoteBlockPart,hij,ite_true, if_true,mul_zero,zero_mul,sub_self]
  · have hden : lambda i-lambda j ≠ 0 := sub_ne_zero.mpr (hgap i j hij)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    simp only [spectralRemoteOffChange,spectralRemoteBlockPart,hij,ite_false, if_false,zero_sub]
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteMatrixOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact matrix realization of the four remote coordinates. -/

namespace DefocusingNLS

theorem spectralRemoteMatrixOperator_mul (M N : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteMatrixOperator (M*N) = spectralRemoteMatrixOperator M*spectralRemoteMatrixOperator N :=
  map_mul spectralRemoteMatrixEquiv M N

theorem spectralRemoteMatrixOperator_sub (M N : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteMatrixOperator (M-N) = spectralRemoteMatrixOperator M-spectralRemoteMatrixOperator N :=
  map_sub spectralRemoteMatrixEquiv M N

theorem spectralRemoteMatrixOperator_inverse (A : SpectralRemoteOperator) :
    spectralRemoteMatrixOperator (spectralRemoteOperatorMatrix A) = A :=
  spectralRemoteMatrixEquiv.apply_symm_apply A

theorem spectralRemoteOperatorMatrix_inverse (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteOperatorMatrix (spectralRemoteMatrixOperator M) = M :=
  spectralRemoteMatrixEquiv.symm_apply_apply M

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteBlockOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The matrix block projection and Sylvester inverse as operators on the
actual four-dimensional remote state space. -/

namespace DefocusingNLS

theorem spectralRemoteBlockOperator_apply (A : SpectralRemoteOperator) :
    spectralRemoteBlockOperator A =
      spectralRemoteMatrixOperator (spectralRemoteBlockPart (spectralRemoteOperatorMatrix A)) := rfl

theorem spectralRemoteBlockPart_idempotent (M : Matrix SpectralRemoteIndex SpectralRemoteIndex ℂ) :
    spectralRemoteBlockPart (spectralRemoteBlockPart M) = spectralRemoteBlockPart M := by
  ext i j
  by_cases h : spectralRemoteBlock i = spectralRemoteBlock j <;>
    simp [spectralRemoteBlockPart,h]

theorem spectralRemoteBlockOperator_idempotent (A : SpectralRemoteOperator) :
    spectralRemoteBlockOperator (spectralRemoteBlockOperator A) = spectralRemoteBlockOperator A := by
  simp only [spectralRemoteBlockOperator_apply,spectralRemoteOperatorMatrix_inverse,
    spectralRemoteBlockPart_idempotent]

theorem spectralRemoteSylvesterOperator_commutator (r : ℝ) (hr : r ≠ 0)
    (lambda : SpectralRemoteIndex → ℂ)
    (hgap : ∀ i j, spectralRemoteBlock i ≠ spectralRemoteBlock j → lambda i ≠ lambda j)
    (A : SpectralRemoteOperator) :
    let D := spectralRemoteMatrixOperator (Matrix.diagonal (fun i => (r : ℂ)^2*lambda i))
    D*spectralRemoteSylvesterOperator r lambda A-
      spectralRemoteSylvesterOperator r lambda A*D = spectralRemoteBlockOperator A-A := by
  dsimp only
  change spectralRemoteMatrixOperator (Matrix.diagonal (fun i => (r : ℂ)^2*lambda i))*
      spectralRemoteMatrixOperator (spectralRemoteOffChange r lambda (spectralRemoteOperatorMatrix A))-
    spectralRemoteMatrixOperator (spectralRemoteOffChange r lambda (spectralRemoteOperatorMatrix A))*
      spectralRemoteMatrixOperator (Matrix.diagonal (fun i => (r : ℂ)^2*lambda i)) =
    spectralRemoteMatrixOperator (spectralRemoteBlockPart (spectralRemoteOperatorMatrix A))-A
  rw [← spectralRemoteMatrixOperator_mul,← spectralRemoteMatrixOperator_mul,
    ← spectralRemoteMatrixOperator_sub,spectralRemote_sylvester r hr lambda _ hgap,
    spectralRemoteMatrixOperator_sub,spectralRemoteMatrixOperator_inverse]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform gaps between the outgoing two-plane and each incoming line.
No gap is imposed within the outgoing block. -/

namespace DefocusingNLS

theorem spectralRemote_root_branch_bounds (h c : ℝ) (hh : h^2 = 1) (hc : |c| ≤ 1/32) :
    ‖homogeneousSpectralLocalizationRemoteRoot h 1 c‖ ≤ 1/8 ∧
      3/8 ≤ ‖homogeneousSpectralLocalizationRemoteRoot h (-1) c‖ := by
  have habs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hcl := (abs_le.mp hc).1
  have hcu := (abs_le.mp hc).2
  have hs0 := Real.sqrt_nonneg (1/16-c)
  have hs2 := Real.sq_sqrt (by linarith : 0 ≤ 1/16-c)
  have hslo : 1/8 ≤ Real.sqrt (1/16-c) := by nlinarith
  have hshi : Real.sqrt (1/16-c) ≤ 3/8 := by nlinarith
  simp only [homogeneousSpectralLocalizationRemoteRoot,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_I,habs,one_mul]
  constructor
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [neg_one_mul,abs_of_nonpos (by linarith)]
    linarith

theorem spectralRemote_root_outgoing_incoming_gap (h k c d : ℝ)
    (hh : h^2 = 1) (hk : k^2 = 1) (hc : |c| ≤ 1/32) (hd : |d| ≤ 1/32) :
    1/4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot h 1 c-
      homogeneousSpectralLocalizationRemoteRoot k (-1) d‖ := by
  have hp := (spectralRemote_root_branch_bounds h c hh hc).1
  have hm := (spectralRemote_root_branch_bounds k d hk hd).2
  have hn := norm_sub_norm_le
    (homogeneousSpectralLocalizationRemoteRoot k (-1) d)
    (homogeneousSpectralLocalizationRemoteRoot h 1 c)
  rw [norm_sub_rev] at hn
  linarith

theorem spectralRemote_root_incoming_gap (c d : ℝ) :
    1/2 ≤ ‖homogeneousSpectralLocalizationRemoteRoot 1 (-1) c-
      homogeneousSpectralLocalizationRemoteRoot (-1) (-1) d‖ := by
  have hs := Real.sqrt_nonneg (1/16-c)
  have ht := Real.sqrt_nonneg (1/16-d)
  have he : homogeneousSpectralLocalizationRemoteRoot 1 (-1) c-
      homogeneousSpectralLocalizationRemoteRoot (-1) (-1) d =
      -Complex.I*((1/2+Real.sqrt (1/16-c)+Real.sqrt (1/16-d) : ℝ) : ℂ) := by
    dsimp only [homogeneousSpectralLocalizationRemoteRoot]
    push_cast
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  linarith

theorem spectralRemote_block_gap (c : Fin 2 → ℝ) (hc : ∀ i, |c i| ≤ 1/32)
    (i j : SpectralRemoteIndex) (hij : spectralRemoteBlock i ≠ spectralRemoteBlock j) :
    1/4 ≤ ‖spectralRemoteDiagonalRoot c i-spectralRemoteDiagonalRoot c j‖ := by
  rcases i with ⟨i,bi⟩
  rcases j with ⟨j,bj⟩
  have hsign (a : Fin 2) : ((if a = 0 then 1 else -1) : ℝ)^2 = 1 := by
    split_ifs <;> norm_num
  by_cases hi : bi = 0
  · by_cases hj : bj = 0
    · simp [spectralRemoteBlock,hi,hj] at hij
    · simpa only [spectralRemoteDiagonalRoot,Prod.fst,Prod.snd,hi,hj,ite_true, if_true,ite_false, if_false] using
        spectralRemote_root_outgoing_incoming_gap _ _ _ _ (hsign i) (hsign j) (hc i) (hc j)
  · by_cases hj : bj = 0
    · have hg := spectralRemote_root_outgoing_incoming_gap _ _ _ _ (hsign j) (hsign i) (hc j) (hc i)
      rw [norm_sub_rev] at hg
      simpa only [spectralRemoteDiagonalRoot,Prod.fst,Prod.snd,hi,hj,ite_true, if_true,ite_false, if_false] using hg
    · have hne : i ≠ j := by
        intro he
        simp [spectralRemoteBlock,hi,hj,he] at hij
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · have hg := spectralRemote_root_incoming_gap (c 0) (c 1)
        change 1/4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot 1 (if bi = 0 then 1 else -1) (c 0)-
          homogeneousSpectralLocalizationRemoteRoot (-1) (if bj = 0 then 1 else -1) (c 1)‖
        rw [ite_eq_right hi,ite_eq_right hj]
        linarith
      · have hg := spectralRemote_root_incoming_gap (c 0) (c 1)
        rw [norm_sub_rev] at hg
        change 1/4 ≤ ‖homogeneousSpectralLocalizationRemoteRoot (-1) (if bi = 0 then 1 else -1) (c 1)-
          homogeneousSpectralLocalizationRemoteRoot 1 (if bj = 0 then 1 else -1) (c 0)‖
        rw [ite_eq_right hi,ite_eq_right hj]
        linarith
      · exact False.elim (hne rfl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolComposition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth functions of uniformly bounded remote coefficients have uniform
fixed-order logarithmic derivative bounds. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_uniform_compact_comp
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : ℕ → ℝ} {f : ℕ → ℝ → A} {g : A → B}
    {O C : Set A} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hg : ContDiffOn ℝ ∞ g O) (hf : HasUniformLogJetBound L 0 f)
    (hmem : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), f n t ∈ C) :
    HasUniformLogJetBound L 0 (fun n t => g (f n t)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.smooth,hmem] with n hn hm
    exact hg.comp hn (fun t ht => hCO (hm t ht))
  · intro k
    let M : A → ℝ := fun x => ∑ i ∈ Finset.range (k+1),
      ‖iteratedFDerivWithin ℝ i g O x‖
    have hMc : ContinuousOn M O := by
      apply continuousOn_finsetSum
      intro i hi
      exact (hg.continuousOn_iteratedFDerivWithin (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hO.uniqueDiffOn).norm
    obtain ⟨C₀,hC₀⟩ := hC.exists_bound_of_continuousOn (hMc.mono hCO)
    let V := max C₀ 0
    have hV : 0 ≤ V := le_max_right _ _
    choose U hU hu using hf.bound
    let D := max (∑ i ∈ Finset.range (k+1), U i) 1
    have hD : 1 ≤ D := le_max_right _ _
    refine ⟨(k.factorial : ℝ)*V*D^k,by positivity,?_⟩
    have hb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), ∀ t ∈ Ioi (L n),
        ‖iteratedDeriv i (f n) t‖ ≤ U i := by
      simpa only [zero_mul,Real.exp_zero,mul_one] using
        ((eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => hu i))
    filter_upwards [hb,hf.smooth,hmem] with n hn hfn hm
    intro t ht
    have hmaps : MapsTo (f n) (Ioi (L n)) O := fun r hr => hCO (hm r hr)
    have houter (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i g O (f n t)‖ ≤ V := by
      have hh : ‖iteratedFDerivWithin ℝ i g O (f n t)‖ ≤ M (f n t) :=
        Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j g O (f n t)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      exact hh.trans ((le_abs_self _).trans ((hC₀ _ (hm t ht)).trans (le_max_left _ _)))
    have hinner (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i (f n) (Ioi (L n)) t‖ ≤ D^i := by
      rw [HasUniformLogJetBound.norm_jet_within _ hfn ht]
      have hsum : U i ≤ ∑ j ∈ Finset.range (k+1), U j :=
        Finset.single_le_sum (f := U) (fun j _ => hU j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
      exact (hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) t ht).trans
        (hsum.trans ((le_max_left _ _).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hD hi)))
    have hc := norm_iteratedFDerivWithin_comp_le hg hfn (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (k : ℕ∞ω) ≤ ∞)
      hO.uniqueDiffOn isOpen_Ioi.uniqueDiffOn hmaps ht houter hinner
    rw [HasUniformLogJetBound.norm_jet_within _ (hg.comp hfn hmaps) ht] at hc
    simpa only [zero_mul,Real.exp_zero,mul_one,Function.comp_def] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform logarithmic jets of the actual leading roots. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemote_root_smooth (h j : ℝ) :
    ContDiffOn ℝ ∞ (homogeneousSpectralLocalizationRemoteRoot h j) (Iio (1/16)) := by
  have hs : ContDiffOn ℝ ∞ (fun c : ℝ => Real.sqrt (1/16-c)) (Iio (1/16)) :=
    (contDiffOn_const.sub contDiffOn_id).sqrt (fun c hc => ne_of_gt (sub_pos.mpr hc))
  have hr : ContDiffOn ℝ ∞ (fun c : ℝ => ((-1/4+j*Real.sqrt (1/16-c) : ℝ) : ℂ))
      (Iio (1/16)) := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.add (contDiffOn_const.mul hs))
  exact contDiffOn_const.mul hr

theorem spectralRemote_root_continuous (h j : ℝ) :
    Continuous (homogeneousSpectralLocalizationRemoteRoot h j) := by
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_id).sqrt)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbolFinite
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coordinate assemblies preserve uniform logarithmic symbols. -/

open Set Filter Topology
namespace DefocusingNLS
namespace HasUniformLogJetBound

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {L : ℕ → ℝ} {sigma : ℝ}

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ → A)
    (hf : ∀ i ∈ s, HasUniformLogJetBound L sigma (f i)) :
    HasUniformLogJetBound L sigma (fun n t => ∑ i ∈ s, f i n t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasUniformLogJetBound.zero (L := L) sigma :
      HasUniformLogJetBound L sigma (fun _ _ => (0 : A)))
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self _ _)).add
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℕ → ℝ → ι → A} (hf : ∀ i, HasUniformLogJetBound L sigma (fun n t => f n t i)) :
    HasUniformLogJetBound L sigma f := by
  have hh := HasUniformLogJetBound.sum Finset.univ
    (fun i n t => (ContinuousLinearMap.single ℝ (fun _ : ι => A) i) (f n t i))
    (fun i _ => (hf i).map (ContinuousLinearMap.single ℝ (fun _ : ι => A) i))
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  funext n t i
  simp only [Finset.sum_apply,ContinuousLinearMap.single_apply]
  simp

end HasUniformLogJetBound
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteGapSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The separated root denominators have uniform logarithmic jets. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

theorem spectralRemoteRootDomain_open : IsOpen spectralRemoteRootDomain := by
  change IsOpen {c : Fin 2 → ℝ | ∀ i, c i < 1/16}
  simpa only [ofPred_forall] using
    (isOpen_iInter_of_finite (fun i : Fin 2 => isOpen_lt (continuous_apply i) continuous_const))

theorem spectralRemote_diagonal_root_smooth (i : SpectralRemoteIndex) :
    ContDiffOn ℝ ∞ (fun c => spectralRemoteDiagonalRoot c i) spectralRemoteRootDomain := by
  apply (spectralRemote_root_smooth (if i.1 = 0 then 1 else -1)
    (if i.2 = 0 then 1 else -1)).comp
      (contDiff_apply ℝ ℝ i.1).contDiffOn
  exact fun c hc => hc i.1

theorem spectralRemote_diagonal_root_continuous (i : SpectralRemoteIndex) :
    Continuous (fun c => spectralRemoteDiagonalRoot c i) :=
  (spectralRemote_root_continuous (if i.1 = 0 then 1 else -1)
    (if i.2 = 0 then 1 else -1)).comp (continuous_apply i.1)

theorem spectralRemote_gap_inverse_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (i j : SpectralRemoteIndex) (hij : spectralRemoteBlock i ≠ spectralRemoteBlock j) :
    HasUniformLogJetBound L 0 (fun n t =>
      (spectralRemoteDiagonalRoot (c n t) i-spectralRemoteDiagonalRoot (c n t) j)⁻¹) := by
  let C : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1/32)
  let O : Set (Fin 2 → ℝ) := spectralRemoteRootDomain ∩
    {x | spectralRemoteDiagonalRoot x i-spectralRemoteDiagonalRoot x j ≠ 0}
  have hO : IsOpen O := spectralRemoteRootDomain_open.inter
    (isOpen_ne_fun ((spectralRemote_diagonal_root_continuous i).sub
      (spectralRemote_diagonal_root_continuous j)) continuous_const)
  have hCO : C ⊆ O := by
    intro x hx
    have hn : ‖x‖ ≤ 1/32 := by simpa only [C,Metric.mem_closedBall,dist_zero_right] using hx
    have hb (k : Fin 2) : |x k| ≤ 1/32 :=
      (show |x k| ≤ ‖x‖ from norm_le_pi_norm x k).trans hn
    refine ⟨fun k => (le_abs_self _).trans_lt ((hb k).trans_lt (by norm_num)),?_⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
      (spectralRemote_block_gap x hb i j hij))
  have hg : ContDiffOn ℝ ∞ (fun x =>
      (spectralRemoteDiagonalRoot x i-spectralRemoteDiagonalRoot x j)⁻¹) O :=
    (((spectralRemote_diagonal_root_smooth i).mono inter_subset_left).sub
      ((spectralRemote_diagonal_root_smooth j).mono inter_subset_left)).inv (fun _ hx => hx.2)
  apply spectralRemote_uniform_compact_comp hO (isCompact_closedBall 0 (1/32)) hCO hg hc
  filter_upwards [hsmall] with n hn
  intro t ht
  change dist (c n t) 0 ≤ 1/32
  rw [dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)).mpr
    (fun k => by simpa only [Real.norm_eq_abs] using hn t ht k)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteHadamardOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A fixed linear map lifts entrywise multipliers to Sylvester operators. -/

namespace DefocusingNLS

theorem spectralRemoteSylvesterOperator_hadamard (r : ℝ) (lambda : SpectralRemoteIndex → ℂ) :
    spectralRemoteSylvesterOperator r lambda =
      spectralRemoteHadamardOperator (((r : ℂ)^2)⁻¹ • spectralRemoteGapMatrix lambda) := by
  apply ContinuousLinearMap.ext
  intro A
  change spectralRemoteMatrixOperator (spectralRemoteOffChange r lambda (spectralRemoteOperatorMatrix A)) = _
  rw [spectralRemoteHadamardOperator_apply]
  congr 1
  ext i j
  by_cases h : spectralRemoteBlock i = spectralRemoteBlock j
  · simp [spectralRemoteOffChange,spectralRemoteGapMatrix,h]
  · simp only [spectralRemoteOffChange,spectralRemoteGapMatrix,h,ite_false, if_false,
      Matrix.hadamard_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteReductionDiagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The bounded diagonal part changes by only two inverse powers. Thus its
leading bound can be fixed before choosing the finite reduction order. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_reduction_diagonal_symbol
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (Lambda B : ℕ → ℝ → SpectralRemoteOperator)
    (P : SpectralRemoteSuperOperator) (K : ℕ → ℝ → SpectralRemoteSuperOperator)
    (hP : ∀ X, P (P X) = P X) (hB : HasUniformLogJetBound L 0 B)
    (hK : HasUniformLogJetBound L (-2) K)
    (hcomm : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X,
      Lambda n t*K n t X-K n t X*Lambda n t = P X-X)
    (m : ℕ) :
    HasUniformLogJetBound L (-2) (fun n t =>
      (spectralRemoteReductionData Lambda B P K (m+1)).1 n t-P (B n t)) := by
  induction m with
  | zero =>
      simpa only [spectralRemoteReductionData,zero_add,sub_self] using
        (HasUniformLogJetBound.zero (L := L) (-2) :
          HasUniformLogJetBound L (-2) (fun _ _ => (0 : SpectralRemoteOperator)))
  | succ m ih =>
      have hr := (spectralRemote_finite_reduction hL Lambda B P K hP hB hK hcomm (m+1)).2.1
      have hr' := hr.mono hL (show -2*((m+1 : ℕ) : ℝ) ≤ -2 by
        push_cast <;> nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have hp := ih.add (hr'.map P)
      convert hp using 1
      all_goals try with_reducible_and_instances rfl
      funext n t
      change (spectralRemoteReductionData Lambda B P K (m+1)).1 n t+
          P ((spectralRemoteReductionData Lambda B P K (m+1)).2 n t)-P (B n t) = _
      abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSylvesterSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform symbols for the actual, separated remote Sylvester inverse. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_gap_entries_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    HasUniformLogJetBound L 0
      (fun n t (ij : SpectralRemoteIndex × SpectralRemoteIndex) =>
        spectralRemoteGapMatrix (spectralRemoteDiagonalRoot (c n t)) ij.1 ij.2) := by
  apply HasUniformLogJetBound.pi
  rintro ⟨i,j⟩
  by_cases hij : spectralRemoteBlock i = spectralRemoteBlock j
  · simpa only [spectralRemoteGapMatrix,hij,ite_true, if_true] using
      (HasUniformLogJetBound.zero (L := L) 0 :
        HasUniformLogJetBound L 0 (fun _ _ => (0 : ℂ)))
  · simpa only [spectralRemoteGapMatrix,hij,ite_false, if_false] using
      (spectralRemote_gap_inverse_symbol hc hsmall i j hij).neg

theorem spectralRemote_sylvester_uniform_symbol
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ} (hL : Tendsto L atTop atTop)
    (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    HasUniformLogJetBound L (-2) (fun n t => spectralRemoteSylvesterOperator
      (Real.exp t) (spectralRemoteDiagonalRoot (c n t))) := by
  have hgap := spectralRemote_gap_entries_symbol hc hsmall
  have he : HasUniformLogJetBound L (-2) (fun (_ : ℕ) (t : ℝ) => (Real.exp (-2*t) : ℂ)) := by
    simpa only [Complex.real_smul,mul_one] using
      HasUniformLogJetBound.of_single (HasLogJetBound.exponential (-2) (1 : ℂ)) hL
  have hp : HasUniformLogJetBound L (-2)
      (fun n t => (Real.exp (-2*t) : ℂ) • (fun ij : SpectralRemoteIndex × SpectralRemoteIndex =>
        spectralRemoteGapMatrix (spectralRemoteDiagonalRoot (c n t)) ij.1 ij.2)) := by
    simpa only [add_zero,ContinuousLinearMap.lsmul_apply] using
      he.bilinear hgap (ContinuousLinearMap.lsmul ℝ ℂ)
  have hres := hp.map (B := SpectralRemoteSuperOperator) {
    toFun := fun v => spectralRemoteHadamardOperatorL (fun i j => v (i,j))
    map_add' := by
      intro v w
      change spectralRemoteHadamardOperatorL
        ((fun i j => v (i,j))+(fun i j => w (i,j))) = _
      exact map_add spectralRemoteHadamardOperatorL _ _
    map_smul' := by
      intro a v
      change spectralRemoteHadamardOperatorL (a • (fun i j => v (i,j))) = _
      exact map_smul spectralRemoteHadamardOperatorL _ _
    cont := spectralRemoteHadamardOperatorL.continuous.comp
      (continuous_pi (fun i => continuous_pi (fun j => continuous_apply (i,j)))) }
  have hident (t : ℝ) : (((Real.exp t : ℝ) : ℂ)^2)⁻¹ = (Real.exp (-2*t) : ℂ) := by
    norm_cast
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    norm_num
  convert hres using 1
  all_goals try with_reducible_and_instances rfl
  funext n t
  rw [spectralRemoteSylvesterOperator_hadamard,hident]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteRootReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite block reduction for the actual remote leading roots. The
Sylvester equations and all uniform derivative bounds are discharged here. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_root_sylvester
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ}
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ X : SpectralRemoteOperator,
      spectralRemoteLeadingOperator (c n t) t*
        spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t)) X-
      spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t)) X*
        spectralRemoteLeadingOperator (c n t) t = spectralRemoteBlockOperator X-X := by
  filter_upwards [hsmall] with n hn
  intro t ht X
  exact spectralRemoteSylvesterOperator_commutator (Real.exp t) (Real.exp_pos t).ne'
    (spectralRemoteDiagonalRoot (c n t))
    (fun i j hij => sub_ne_zero.mp (norm_pos_iff.mp
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4)
        (spectralRemote_block_gap (c n t) (hn t ht) i j hij)))) X

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteUniformExponent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The bounded-part exponent is chosen before the finite reduction order. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRemote_uniform_exponent_oai
    {L : ℕ → ℝ} {c : ℕ → ℝ → Fin 2 → ℝ} (hL : Tendsto L atTop atTop)
    (B : ℕ → ℝ → SpectralRemoteOperator) (hc : HasUniformLogJetBound L 0 c)
    (hsmall : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ∀ i, |c n t i| ≤ 1/32)
    (hB : HasUniformLogJetBound L 0 B) :
    let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
    let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      let d := spectralRemoteReductionData Lambda B spectralRemoteBlockOperator K (m+1)
      ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖d.1 n t‖ ≤ C ∧ ‖d.1 n t+d.2 n t‖ ≤ C := by
  dsimp only
  let Lambda := fun n t => spectralRemoteLeadingOperator (c n t) t
  let K := fun n t => spectralRemoteSylvesterOperator (Real.exp t) (spectralRemoteDiagonalRoot (c n t))
  have hK := spectralRemote_sylvester_uniform_symbol hL hc hsmall
  have hcomm := spectralRemote_root_sylvester hsmall
  obtain ⟨C,hC,hb⟩ := hB.bound 0
  have hb' : ∀ᶠ n in atTop, ∀ t ∈ Ioi (L n), ‖B n t‖ ≤ C := by
    simpa only [iteratedDeriv_zero,zero_mul,Real.exp_zero,mul_one] using hb
  refine ⟨‖spectralRemoteBlockOperator‖*C+2,by positivity,?_⟩
  intro m
  have hdiag := spectralRemote_reduction_diagonal_symbol hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm m
  have hrem := (spectralRemote_finite_reduction hL Lambda B spectralRemoteBlockOperator K
    spectralRemoteBlockOperator_idempotent hB hK hcomm (m+1)).2.1
  have hdsmall := hdiag.eventually_small hL (by norm_num : (-2 : ℝ) < 0) 1 (by norm_num)
  have hrsmall := hrem.eventually_small hL
    (by push_cast <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]) 1 (by norm_num)
  filter_upwards [hb',hdsmall,hrsmall] with n hn hdn hrn
  intro t ht
  let A := (spectralRemoteReductionData Lambda B spectralRemoteBlockOperator K (m+1)).1 n t
  let R := (spectralRemoteReductionData Lambda B spectralRemoteBlockOperator K (m+1)).2 n t
  have hPA : ‖spectralRemoteBlockOperator (B n t)‖ ≤ ‖spectralRemoteBlockOperator‖*C :=
    (spectralRemoteBlockOperator.le_opNorm (B n t)).trans
      (mul_le_mul_of_nonneg_left (hn t ht) (norm_nonneg _))
  have hA : ‖A‖ ≤ 1+‖spectralRemoteBlockOperator‖*C := by
    have hh : ‖A‖ ≤ ‖A-spectralRemoteBlockOperator (B n t)‖+
        ‖spectralRemoteBlockOperator (B n t)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (A-spectralRemoteBlockOperator (B n t))
        (spectralRemoteBlockOperator (B n t))
    exact hh.trans (add_le_add (hdn t ht).le hPA)
  have hR : ‖R‖ ≤ 1 := (hrn t ht).le
  change ‖A‖ ≤ _ ∧ ‖A+R‖ ≤ _
  constructor
  · linarith
  · have hh := (norm_add_le A R).trans (add_le_add hA hR)
    linarith

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralRemote_uniform_exponent_oai := @OAI.DefocusingNLS.spectralRemote_uniform_exponent_oai
