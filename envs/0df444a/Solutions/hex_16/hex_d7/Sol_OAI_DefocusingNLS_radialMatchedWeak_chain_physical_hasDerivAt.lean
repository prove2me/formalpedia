-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedWeak_chain_physical_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:05.307543+00:00
-- url     : https://prove2.me/submissions/e4184a94-ce0a-46c6-998e-2822625dbef6

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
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
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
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
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_fd.hex_18.Thm_OAI_DefocusingNLS_radialMatchedWeak_chain_flux_hasDerivAt
import Theorems.hex_4f.hex_63.Thm_OAI_DefocusingNLS_spectralFluxState_hasDerivAt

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedInnerAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralODESmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A small smooth-ODE bridge for the explicit exterior profile. -/

open Set
open scoped ContDiff
namespace DefocusingNLS

theorem spectralODE_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E) (v : ℝ → E)
    (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (hv : ∀ x, HasDerivAt v (F x (v x)) x) : ContDiff ℝ ∞ v := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h : ContDiffOn ℝ ∞ v (Icc (x-1) (x+1)) := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (f := F) (u := (univ : Set E)) hF.contDiffOn
    · exact fun t _ => (hv t).hasDerivWithinAt
    · exact fun _ _ => mem_univ _
  exact h.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeExteriorSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit free exterior and its mass are smooth away from zero. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialFreeSlowJet_contDiff (q m : ℂ) (hq : -1 < q.re) :
    ContDiff ℝ ∞ (radialFreeSlowJet q m) := by
  apply spectralODE_contDiff
    (fun t V => (0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*V.2)+radialExteriorErrorMatrix (-2*q) V)
    (radialFreeSlowJet q m) _ (radialFreeSlowJet_hasDerivAt q m hq)
  have hM : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => radialExteriorErrorMatrix (-2*q) p.2) :=
    (radialExteriorErrorMatrix (-2*q)).contDiff.comp contDiff_snd
  have hE : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) =>
      ((0 : ℂ),-Complex.I*(Real.exp (2*p.1)/2 : ℝ)*p.2.2)) := by
    have hr : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => Real.exp (2*p.1)/2) := by fun_prop
    have hc := Complex.ofRealCLM.contDiff.comp hr
    exact contDiff_const.prodMk ((contDiff_const.mul hc).mul contDiff_snd.snd)
  exact hE.add hM

theorem radialShootingFreeExterior_contDiffOn (z : ProfileMatchingBall) :
    ContDiffOn ℝ ∞ (radialShootingFreeExterior z) (Ioi 0) := by
  have hq : -1 < (radialShootingQ z).re := by simp [radialShootingQ]
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono (fun x hx => hx.ne')
  have hExp : ContDiffOn ℝ ∞
      (fun r : ℝ => Complex.exp ((-2*radialShootingQ z)*(Real.log r : ℂ))) (Ioi 0) :=
    Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog))
  exact hExp.mul ((radialFreeSlowJet_contDiff _ _ hq).fst.comp_contDiffOn hlog)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free H profile solves the stationary radial equation in physical radius. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeJet_fst (z : ProfileMatchingBall) (r : ℝ) :
    (radialShootingFreeJet z r).1=radialShootingFreeExterior z r := rfl

theorem radialShootingFreeJet_hasDerivAt (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialShootingFreeJet z)
      ((radialShootingFreeJet z r).2,
       -radialFreeCoefficient r*(radialShootingFreeJet z r).2-
         (radialShootingB (profileMatchingParameter z) : ℂ)*(radialShootingFreeJet z r).1) r := by
  let q := radialShootingQ z
  let J := radialFreeSlowJet q (radialShootingM z)
  have hq : -1 < q.re := by simp [q,radialShootingQ]
  have hJ : HasDerivAt J ((J (Real.log r)).2,
      -(2*(-2*q)+10)*(J (Real.log r)).2-
      ((-2*q)*((-2*q)+10)-0)*(J (Real.log r)).1-
      1*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(J (Real.log r)).2+0) (Real.log r) := by
    apply (radialFreeSlowJet_hasDerivAt q (radialShootingM z) hq (Real.log r)).congr_deriv
    apply Prod.ext
    · simp [J,radialExteriorErrorMatrix]
    · simp only [Prod.snd_add,radialExteriorErrorMatrix,ContinuousLinearMap.prod_apply,
        neg_apply,add_apply,smul_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',smul_eq_mul]
      dsimp only [J]
      ring
  apply (spectralPhysicalJet_hasDerivAt 1 (-2*q) 0 J r hr 0 hJ).congr_deriv
  apply Prod.ext
  · rfl
  · dsimp only [radialFreeCoefficient,radialShootingFreeJet,J,q,radialShootingQ]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem radialShootingFreeExterior_hasDerivAt (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialShootingFreeExterior z) (radialShootingFreeJet z r).2 r :=
  (radialShootingFreeJet_hasDerivAt z r hr).fst

theorem radialShootingFreeExterior_hasDerivAt_deriv (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (deriv (radialShootingFreeExterior z))
      (-radialFreeCoefficient r*deriv (radialShootingFreeExterior z) r-
        (radialShootingB (profileMatchingParameter z) : ℂ)*radialShootingFreeExterior z r) r := by
  have he : deriv (radialShootingFreeExterior z) =ᶠ[nhds r] fun x => (radialShootingFreeJet z x).2 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (radialShootingFreeExterior_hasDerivAt z x hx).deriv
  have hd₀ : HasDerivAt (fun x => (radialShootingFreeJet z x).2)
      (-radialFreeCoefficient r*(radialShootingFreeJet z r).2-
        (radialShootingB (profileMatchingParameter z) : ℂ)*(radialShootingFreeJet z r).1) r :=
    (radialShootingFreeJet_hasDerivAt z r hr).snd
  have hd := hd₀.congr_of_eventuallyEq he
  simpa only [(radialShootingFreeExterior_hasDerivAt z r hr).deriv,radialShootingFreeJet_fst] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalLog
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonvanishing and the exact logarithmic derivative of the physical free profile. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeSlowValue_ne_zero (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    (radialFreeSlowJet (radialShootingQ z) (radialShootingM z) (Real.log r)).1 ≠ 0 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr
  have he : Real.exp (2*Real.log r)=r^2 := by rw [two_mul,Real.exp_add,Real.exp_log hr0]; ring
  have harg : radialFreeSlowArgument (Real.log r)=freeRadialArgument r := by
    simp only [radialFreeSlowArgument,freeRadialArgument,he]
  have hx : freeRadialArgument r ≠ 0 := Complex.slitPlane_ne_zero (freeRadialArgument_mem_slit hr0)
  change radialShootingM z*(radialFreeSlowArgument (Real.log r)^radialShootingQ z*
    regularizedSlowSolution (radialShootingQ z) 6 (radialFreeSlowArgument (Real.log r))) ≠ 0
  rw [harg]
  exact mul_ne_zero (radialShootingM_ne_zero z)
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hx))
      (radialShootingRaw_ne_zero (profileMatchingParameter z) r hr))

theorem radialShootingFreeExterior_ne_zero (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    radialShootingFreeExterior z r ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (radialShootingFreeSlowValue_ne_zero z r hr)

theorem radialShootingFreeExterior_log (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    deriv (radialShootingFreeExterior z) r/radialShootingFreeExterior z r=
      radialFreeLog (radialShootingB (profileMatchingParameter z)) r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr
  have hj := radialFreeSlow_physical_log (radialShootingB (profileMatchingParameter z)) r hr0
    (radialShootingM z) (radialShootingFreeSlowValue_ne_zero z r hr)
  rw [(radialShootingFreeExterior_hasDerivAt z r hr0).deriv]
  unfold radialShootingFreeJet spectralPhysicalJet radialShootingFreeExterior
  have hn := radialShootingFreeSlowValue_ne_zero z r hr
  have hexp := Complex.exp_ne_zero ((-2*radialShootingQ z)*(Real.log r : ℂ))
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  rw [← hj]
  change (Complex.exp _/(r : ℂ)*((-2*radialShootingQ z)*_+_))/(Complex.exp _*_)=_
  unfold radialShootingQ
  field_simp

theorem radialShooting_radius_square (w : RadialShootingDisk) :
    (radialShootingR w)^2/4=radialShootingZ w := by
  have hZ : 0 ≤ radialShootingZ w := by
    have hh := (ProfileCertificate.disk_coordinates w).2
    dsimp [radialShootingZ]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hh ⊢
    linarith [(abs_le.mp hh).1]
  exact freeProfileRadius_sq hZ

theorem radialShootingFreeExterior_neumann (z : ProfileMatchingBall)
    (hz : diskProfile (profileMatchingParameter z)=0) :
    deriv (radialShootingFreeExterior z) (radialShootingR (profileMatchingParameter z))=0 := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := by dsimp only [L] <;> linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]
  have h := radialShootingFreeExterior_log z L le_rfl
  rw [radialFreeLog_eq_j _ _ hL,radialShooting_radius_square] at h
  change freeProfileJ (radialShootingB (profileMatchingParameter z))
    (radialShootingZ (profileMatchingParameter z))=0 at hz
  rw [hz,mul_zero] at h
  exact (div_eq_iff (radialShootingFreeExterior_ne_zero z L le_rfl)).mp h |>.trans (zero_mul _)

theorem radialShootingFreeExterior_boundary (z : ProfileMatchingBall) (hz : z.val.1=0) :
    radialShootingFreeExterior z innerBoundaryRadius=
      (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1 := by
  have he : -2*radialShootingQ z=2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    unfold radialShootingQ
    ring
  unfold radialShootingFreeExterior
  rw [he]
  change Complex.exp _*radialFreeSlowValue _ _ _=_
  rw [radialShooting_free_value]
  simp only [radialShootingValue,hz,zero_div,add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeMatchedIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! At a limiting matching zero, the inner IVP and the outgoing H profile coincide. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialFreeInner_physical (z : ProfileMatchingBall)
    (hz : diskProfile (profileMatchingParameter z)=0) :
    let L := radialShootingR (profileMatchingParameter z)
    EqOn (fun r => (radialFreeInnerJet (profileMatchingParameter z) r).1)
      (fun r => radialShootingFreeExterior z r/radialShootingFreeExterior z L)
      (Icc L innerBoundaryRadius) := by
  intro L
  let Q := radialShootingFreeExterior z
  let F := fun r => Q (max L r)/Q L
  let G := fun r => deriv Q (max L r)/Q L
  have hL : 0 < L := by dsimp only [L] <;> linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]
  have hQ (r : ℝ) (hr : 0 < r) := radialShootingFreeExterior_hasDerivAt z r hr
  have hD (r : ℝ) (hr : 0 < r) := radialShootingFreeExterior_hasDerivAt_deriv z r hr
  have hQc : ContinuousOn Q (Ioi 0) := fun r hr => (hQ r hr).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (deriv Q) (Ioi 0) := fun r hr => (hD r hr).continuousAt.continuousWithinAt
  have hF : Continuous F :=
    (hQc.comp_continuous (continuous_const.max continuous_id)
      (fun r => hL.trans_le (le_max_left L r))).div_const _
  have hG : Continuous G :=
    (hDc.comp_continuous (continuous_const.max continuous_id)
      (fun r => hL.trans_le (le_max_left L r))).div_const _
  have hne : Q L ≠ 0 := radialShootingFreeExterior_ne_zero z L le_rfl
  have hF₀ : F L=1 := by simp only [F,max_self,div_self hne]
  have hG₀ : G L=0 := by
    dsimp only [G]
    rw [max_self]
    change deriv (radialShootingFreeExterior z) L/radialShootingFreeExterior z L=0
    rw [radialShootingFreeExterior_neumann z hz,zero_div]
  have hDE (r : ℝ) (hr : r ∈ Ioo L innerBoundaryRadius) :
      HasDerivAt F (G r) r ∧ HasDerivAt G
        (-radialFreeCoefficient r*G r-(radialShootingB (profileMatchingParameter z) : ℂ)*F r) r := by
    have heF : F =ᶠ[nhds r] fun t => Q t/Q L := by
      filter_upwards [Ioi_mem_nhds hr.1] with t ht
      change L < t at ht
      simp only [F,max_eq_right ht.le]
    have heG : G =ᶠ[nhds r] fun t => deriv Q t/Q L := by
      filter_upwards [Ioi_mem_nhds hr.1] with t ht
      change L < t at ht
      simp only [G,max_eq_right ht.le]
    have hQd : deriv Q r=(radialShootingFreeJet z r).2 := (hQ r (hL.trans hr.1)).deriv
    constructor
    · simpa only [G,max_eq_right hr.1.le,hQd] using
        ((hQ r (hL.trans hr.1)).div_const (Q L)).congr_of_eventuallyEq heF
    · apply (((hD r (hL.trans hr.1)).div_const (Q L)).congr_of_eventuallyEq heG).congr_deriv
      dsimp only [F,G]
      rw [max_eq_right hr.1.le]
      ring
  obtain ⟨hFI,hGI⟩ := radial_free_integral_of_derivatives
    (radialShootingB (profileMatchingParameter z)) L innerBoundaryRadius hL F G hF hG hF₀ hG₀ hDE
  have hS := radial_free_components_state (radialShootingB (profileMatchingParameter z))
    L innerBoundaryRadius hL F G hF hG 1 0 hFI (by simpa only [zero_add] using hGI)
  obtain ⟨hJ,hJI,hJD,_⟩ := radialFreeInnerJet_spec (profileMatchingParameter z)
  have hT := radial_free_components_state (radialShootingB (profileMatchingParameter z))
    L innerBoundaryRadius hL _ _ hJ.fst hJ.snd 1 0 hJI (by simpa only [zero_add] using hJD)
  have hp := radialShooting_geometry (profileMatchingParameter z)
  have he := radial_free_integral_unique (radialShootingB (profileMatchingParameter z))
    L innerBoundaryRadius hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    (radialFreeInnerJet (profileMatchingParameter z)) (fun r => (F r,G r)) hJ (hF.prodMk hG) hT hS
  intro r hr
  have hv := congrArg Prod.fst (he hr)
  simpa only [F,max_eq_right hr.1] using hv

theorem radialShootingFreeExterior_core_value (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0) :
    radialShootingFreeExterior z (radialShootingR (profileMatchingParameter z))=1 := by
  have hp := radialShooting_geometry (profileMatchingParameter z)
  have he := radialFreeInner_physical z hz ⟨hp.2.2.2.1,le_rfl⟩
  dsimp only at he
  rw [radialShootingFreeExterior_boundary z hz₁] at he
  have hne := radialFreeInner_boundary_ne_zero (profileMatchingParameter z)
  have hq := radialShootingFreeExterior_ne_zero z (radialShootingR (profileMatchingParameter z)) le_rfl
  have hmul := (eq_div_iff hq).mp he
  apply mul_left_cancel₀ hne
  simpa only [mul_one] using hmul

theorem radialMatchedFreeProfile_eq_physical (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (r : ℝ) (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    radialMatchedFreeProfile z r=radialShootingFreeExterior z r := by
  by_cases hb : r ≤ innerBoundaryRadius
  · rcases hr.eq_or_lt with hr | hr
    · rw [← hr,radialShootingFreeExterior_core_value z hz₁ hz]
      simp only [radialMatchedFreeProfile,ite_eq_left (radialShooting_geometry (profileMatchingParameter z)).2.2.2.1,
        ite_eq_left le_rfl]
    · rw [radialMatchedFreeProfile,ite_eq_left hb,ite_eq_right (not_le.mpr hr)]
      have he := radialFreeInner_physical z hz ⟨hr.le,hb⟩
      simpa only [radialShootingFreeExterior_core_value z hz₁ hz,div_one] using he
  · simp only [radialMatchedFreeProfile,ite_eq_right hb]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightExt
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficient multiplier depends only on the density. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralRadialWeightMultiplier_eq_of_density (R : ℝ)
    (w v : SpectralHarmonicWeight R) (h : w.density=v.density) :
    spectralRadialWeightMultiplier R w=spectralRadialWeightMultiplier R v := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [spectralL2ComplexMultiplier_ae (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound f,
    spectralL2ComplexMultiplier_ae (radialPressureMeasure R) v.density
      v.radial_measurable v.bound v.radial_bound f] with r hw hv
  dsimp only [spectralRadialWeightMultiplier]
  rw [hw,hv,h]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCoreBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched-profile limiting pencil satisfies the regular core interface conditions. -/

open Set Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeMass_core (z : ProfileMatchingBall) (r : ℝ)
    (hr : r ≤ radialShootingR (profileMatchingParameter z)) :
    radialMatchedFreeMassFunction z r=1 := by
  have hb := (radialShooting_geometry (profileMatchingParameter z)).2.2.2.1
  simp only [radialMatchedFreeMassFunction,radialMatchedFreeProfile,
    ite_eq_left (hr.trans hb),ite_eq_left hr,norm_one,one_pow]

theorem radialMatchedFreeMass_pos (z : ProfileMatchingBall) (r : ℝ) (hr : 0 ≤ r) :
    0 < radialMatchedFreeMassFunction z r :=
  sq_pos_of_pos (norm_pos_iff.mpr
    (radialMatchedFreeProfile_ne_zero (fun n => n) strictMono_id (fun _ => z) z
      tendsto_const_nhds r hr))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeCurrent
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting mass average is the physical current of the matched free profile. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeCurrent_hasDerivAt (z : ProfileMatchingBall)
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialWeightedFlux (radialShootingFreeExterior z))
      (6*Complex.normSq (radialShootingFreeExterior z r)-
        11/r*radialWeightedFlux (radialShootingFreeExterior z) r) r := by
  have hQ := radialShootingFreeExterior_hasDerivAt z r hr
  have hD := radialShootingFreeExterior_hasDerivAt_deriv z r hr
  have he : deriv (deriv (radialShootingFreeExterior z)) r+
      (11/r : ℝ)*deriv (radialShootingFreeExterior z) r+
      Complex.I*((r/2 : ℝ)*deriv (radialShootingFreeExterior z) r+
        (0 : ℂ)*radialShootingFreeExterior z r)+
      ((radialShootingB (profileMatchingParameter z)+1 : ℝ) : ℂ)*
        radialShootingFreeExterior z r=
      oddPowerNonlinearity 0 (radialShootingFreeExterior z r) := by
    rw [hD.deriv]
    simp only [oddPowerNonlinearity,pow_zero,mul_one,zero_mul,add_zero,
      Complex.ofReal_add,Complex.ofReal_one,radialFreeCoefficient]
    push_cast
    ring
  simpa only [mul_zero,sub_zero] using radialWeightedFlux_hasDerivAt 0 0
    (radialShootingB (profileMatchingParameter z)+1) r hr.ne'
    (radialShootingFreeExterior z) hQ.differentiableAt hD.differentiableAt he

theorem radialMatchedFreeTransport_hasDerivAt (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (radialMatchedFreeTransportFunction z)
      (6*radialMatchedFreeMassFunction z r-11/r*radialMatchedFreeTransportFunction z r) r := by
  have hd := ((hasDerivAt_id r).mul
    (hasDerivAt_radialAverage (radialMatchedFreeMassFunction z) hc r hr)).const_mul 6
  apply hd.congr_deriv
  dsimp only [radialMatchedFreeTransportFunction,id_eq]
  field_simp [hr]
  ring

theorem radialMatchedFreeTransport_core (z : ProfileMatchingBall) :
    radialMatchedFreeTransportFunction z (radialShootingR (profileMatchingParameter z))=
      radialShootingR (profileMatchingParameter z)/2 := by
  have hL : 0 ≤ radialShootingR (profileMatchingParameter z) :=
    le_trans (by norm_num) (radialShooting_geometry (profileMatchingParameter z)).2.1
  unfold radialMatchedFreeTransportFunction
  rw [radialAverage_congr _ (fun _ => (1 : ℝ)) _ hL
    (fun r hr => radialMatchedFreeMass_core z r hr.2),radialAverage_const]
  ring

theorem radialMatchedFreeTransport_eq_current (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hR : radialShootingR (profileMatchingParameter z) ≤ R) :
    radialMatchedFreeTransportFunction z R=
      radialWeightedFlux (radialShootingFreeExterior z) R := by
  let L := radialShootingR (profileMatchingParameter z)
  let Q := radialShootingFreeExterior z
  let A := radialMatchedFreeTransportFunction z
  let F := fun r : ℝ => r^11*(A r-radialWeightedFlux Q r)
  have hL : 0 < L := by dsimp only [L] <;> linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]
  have hQc : ContinuousOn Q (Icc L R) :=
    (radialShootingFreeExterior_contDiffOn z).continuousOn.mono
      (fun r hr => hL.trans_le hr.1)
  have hDc : ContinuousOn (deriv Q) (Icc L R) := fun r hr =>
    (radialShootingFreeExterior_hasDerivAt_deriv z r (hL.trans_le hr.1)).continuousAt.continuousWithinAt
  have hAc : Continuous A := continuous_const.mul
    (continuous_id.mul (continuous_radialAverage _ hc))
  have hFc : ContinuousOn F (Icc L R) := by
    dsimp only [F,radialWeightedFlux]
    fun_prop
  have hFd (r : ℝ) (hr : r ∈ Ioo L R) : HasDerivAt F 0 r := by
    have hr0 := hL.trans hr.1
    have hμ : radialMatchedFreeMassFunction z r=Complex.normSq (Q r) := by
      rw [radialMatchedFreeMassFunction,radialMatchedFreeProfile_eq_physical z hz₁ hz r hr.1.le]
      exact Complex.sq_norm _
    have hd := ((hasDerivAt_id r).pow 11).mul
      ((radialMatchedFreeTransport_hasDerivAt z hc r hr0.ne').sub
        (radialShootingFreeCurrent_hasDerivAt z r hr0))
    apply hd.congr_deriv
    dsimp only [id_eq,Pi.pow_apply]
    rw [hμ]
    change _*(A r-radialWeightedFlux Q r)+r^11*
      ((6*Complex.normSq (Q r)-11/r*A r)-
        (6*Complex.normSq (Q r)-11/r*radialWeightedFlux Q r))=0
    field_simp [hr0.ne']
    ring
  have hInt : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume L R :=
    intervalIntegrable_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hFc hFd hInt
  have hFL : F L=0 := by
    dsimp only [F,A,Q,radialWeightedFlux,L]
    rw [radialMatchedFreeTransport_core,radialShootingFreeExterior_core_value z hz₁ hz,
      radialShootingFreeExterior_neumann z hz]
    simp
  have he' : (0 : ℝ)=F R-F L := by
    simpa only [intervalIntegral.integral_zero] using he
  have hFR : F R=0 := by linarith
  have hRp : 0 < R := hL.trans_le hR
  have hd : A R-radialWeightedFlux Q R=0 :=
    (mul_eq_zero.mp hFR).resolve_left (pow_ne_zero 11 hRp.ne')
  exact sub_eq_zero.mp hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeGaugeCoefficient
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first-order coefficient cancelled by the free profile gauge. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeMass_eq_normSq (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (r : ℝ) (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    radialMatchedFreeMassFunction z r=Complex.normSq (radialShootingFreeExterior z r) := by
  rw [radialMatchedFreeMassFunction,radialMatchedFreeProfile_eq_physical z hz₁ hz r hr]
  exact Complex.sq_norm _

theorem radialMatchedFreeMass_hasDerivAt (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (r : ℝ) (hr : radialShootingR (profileMatchingParameter z) < r) :
    HasDerivAt (radialMatchedFreeMassFunction z)
      (2*(star (radialShootingFreeExterior z r)*deriv (radialShootingFreeExterior z) r).re) r := by
  have hr0 : 0 < r := lt_trans
    (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr
  have hQ := (radialShootingFreeExterior_hasDerivAt z r hr0).differentiableAt.hasDerivAt
  have he : radialMatchedFreeMassFunction z =ᶠ[nhds r]
      fun t => Complex.normSq (radialShootingFreeExterior z t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact radialMatchedFreeMass_eq_normSq z hz₁ hz t (le_of_lt ht)
  have hμ : HasDerivAt (fun t => Complex.normSq (radialShootingFreeExterior z t))
      (2*(star (radialShootingFreeExterior z r)*deriv (radialShootingFreeExterior z) r).re) r := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hQ.star.mul hQ)
    refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
    · beta_reduce
      simp [Complex.normSq_apply,Complex.mul_re]
    · simp [Complex.mul_re]
      ring
  exact hμ.congr_of_eventuallyEq he

theorem radialFreeGaugeCoefficient_algebra (q dq : ℂ) (r : ℝ) :
    (((2*(star q*dq).re : ℝ) : ℂ)+
        Complex.I*((r/2*Complex.normSq q+2*(star q*dq).im : ℝ) : ℂ))*q=
      (Complex.normSq q : ℂ)*(2*dq+Complex.I*(r/2 : ℝ)*q) := by
  apply Complex.ext <;>
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem radialMatchedFreeGaugeCoefficient (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    (((2*(star (radialShootingFreeExterior z r)*deriv (radialShootingFreeExterior z) r).re : ℝ) : ℂ)+
        Complex.I*(radialMatchedFreeTransportFunction z r : ℂ))*radialShootingFreeExterior z r=
      (radialMatchedFreeMassFunction z r : ℂ)*
        (2*deriv (radialShootingFreeExterior z) r+
          Complex.I*(r/2 : ℝ)*radialShootingFreeExterior z r) := by
  rw [radialMatchedFreeTransport_eq_current z hz₁ hz hc r hr,
    radialMatchedFreeMass_eq_normSq z hz₁ hz r hr]
  exact radialFreeGaugeCoefficient_algebra _ _ r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeConjugate
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two physical free gauge profiles and their conjugate equations. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeExterior_equation (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    deriv (deriv (radialShootingFreeExterior z)) r+
      (11/(r : ℂ)+Complex.I*(r : ℂ)/2)*deriv (radialShootingFreeExterior z) r+
      (radialShootingB (profileMatchingParameter z) : ℂ)*radialShootingFreeExterior z r=0 := by
  rw [(radialShootingFreeExterior_hasDerivAt_deriv z r hr).deriv]
  dsimp only [radialFreeCoefficient]
  push_cast
  ring

theorem radialShootingFreeConjugate_equation (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    deriv (deriv (fun t => star (radialShootingFreeExterior z t))) r+
      (11/(r : ℂ)-Complex.I*(r : ℂ)/2)*
        deriv (fun t => star (radialShootingFreeExterior z t)) r+
      (radialShootingB (profileMatchingParameter z) : ℂ)*star (radialShootingFreeExterior z r)=0 := by
  have he := congrArg star (radialShootingFreeExterior_equation z r hr)
  rw [deriv.star',deriv.star']
  simpa [sub_eq_add_neg,neg_div] using he

theorem radialMatchedFreeConjugateGaugeCoefficient (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    (((2*(star (radialShootingFreeExterior z r)*deriv (radialShootingFreeExterior z) r).re : ℝ) : ℂ)-
        Complex.I*(radialMatchedFreeTransportFunction z r : ℂ))*star (radialShootingFreeExterior z r)=
      (radialMatchedFreeMassFunction z r : ℂ)*
        (2*star (deriv (radialShootingFreeExterior z) r)-
          Complex.I*(r/2 : ℝ)*star (radialShootingFreeExterior z r)) := by
  have he := congrArg star (radialMatchedFreeGaugeCoefficient z hz₁ hz hc r hr)
  simpa [sub_eq_add_neg] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeCoefficientSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smoothness of the matched limiting coefficients on the whole open exterior. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeMass_contDiffOn_matched (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0) :
    ContDiffOn ℝ ∞ (radialMatchedFreeMassFunction z)
      (Ioi (radialShootingR (profileMatchingParameter z))) := by
  have hL : 0 < radialShootingR (profileMatchingParameter z) :=
    lt_of_lt_of_le (by norm_num) (radialShooting_geometry (profileMatchingParameter z)).2.1
  have hQ := (radialShootingFreeExterior_contDiffOn z).mono
    (fun _ hx => hL.trans hx)
  apply (hQ.norm_sq ℂ).congr
  intro r hr
  exact congrArg (fun q : ℂ => ‖q‖^2) (radialMatchedFreeProfile_eq_physical z hz₁ hz r (le_of_lt hr))

theorem radialMatchedFreeTransport_contDiffOn_matched (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (α β : ℝ)
    (hα : radialShootingR (profileMatchingParameter z) < α) :
    ContDiffOn ℝ ∞ (radialMatchedFreeTransportFunction z) (Icc α β) := by
  let μ := radialMatchedFreeMassFunction z
  have hα0 : 0 < α := lt_trans
    (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hα
  have hμ : ContDiffOn ℝ ∞ μ (Icc α β) :=
    (radialMatchedFreeMass_contDiffOn_matched z hz₁ hz).mono
      (fun _ hr => hα.trans_le hr.1)
  have hμt : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => μ p.1) ((Icc α β) ×ˢ univ) :=
    hμ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1) ((Icc α β) ×ˢ univ) := by fun_prop
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2) ((Icc α β) ×ˢ univ) := by fun_prop
  have hn (p : ℝ × ℝ) (hp : p ∈ (Icc α β) ×ˢ univ) : p.1 ≠ 0 :=
    (hα0.trans_le hp.1.1).ne'
  have hF : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => μ p.1/p.1-12*p.2/p.1) ((Icc α β) ×ˢ univ) :=
    (hμt.div ht hn).sub ((contDiffOn_const.mul hy).div ht hn)
  have hS : ContDiffOn ℝ ∞ (radialAverage μ) (Icc α β) := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (f := fun t y => μ t/t-12*y/t) (u := (univ : Set ℝ)) hF
    · intro x hx
      exact (hasDerivAt_radialAverage μ hc x (hα0.trans_le hx.1).ne').hasDerivWithinAt
    · exact fun _ _ => mem_univ _
  exact contDiffOn_const.mul (contDiffOn_id.mul hS)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth coefficient regularity propagates to the classical flux state on an annulus. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFluxField_contDiffOn (ell : ℕ) (μ A : ℝ → ℝ) (c ζ : ℂ) (s : Set ℝ)
    (hμ : ContDiffOn ℝ ∞ μ s) (hA : ContDiffOn ℝ ∞ A s)
    (hμ0 : ∀ r ∈ s, μ r ≠ 0) (hr0 : ∀ r ∈ s, r ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => spectralFluxField ell (μ p.1) (A p.1) c ζ p.1 p.2)
      (s ×ˢ univ) := by
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (μ p.1 : ℂ)) (s ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hμ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1))
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (A p.1 : ℂ)) (s ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hA.comp contDiff_fst.contDiffOn (fun _ hp => hp.1))
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (p.1 : ℂ)) (s ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn contDiff_fst.contDiffOn
  have hm0 (p : ℝ × E₄) (hp : p ∈ s ×ˢ univ) : (μ p.1 : ℂ) ≠ 0 :=
    by exact_mod_cast hμ0 p.1 hp.1
  have hr11 (p : ℝ × E₄) (hp : p ∈ s ×ˢ univ) : (p.1 : ℂ)^11 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hr0 p.1 hp.1)
  have h11 := hr.pow 11
  have h9 := hr.pow 9
  have h00 : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.1.1) (s ×ˢ univ) := by fun_prop
  have h01 : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.1.2) (s ×ˢ univ) := by fun_prop
  have h10 : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.2.1) (s ×ˢ univ) := by fun_prop
  have h11' : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => p.2.2.2) (s ×ˢ univ) := by fun_prop
  exact (((h10.mul (h11.inv hr11)).add (ha.mul h01)).mul (hm.inv hm0)).prodMk
    (((h11'.mul (h11.inv hr11)).sub (ha.mul h00)).mul (hm.inv hm0)) |>.prodMk
      (((((contDiffOn_const.mul h9).mul hm).mul h00).sub
        (((contDiffOn_const.mul h11).mul hm).mul h01)).prodMk
       ((((contDiffOn_const.mul h9).mul hm).mul h01).add
        (((contDiffOn_const.mul h11).mul hm).mul h00)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxLocalSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local smoothness of the actual flux ODE throughout the free exterior. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFluxSolution_contDiffOn (ell : ℕ) (μ A : ℝ → ℝ)
    (c ζ : ℂ) (l R : ℝ) (hl : 0 < l) (U : ℝ → E₄)
    (hμ : ∀ α β : ℝ, l < α → β < R → ContDiffOn ℝ ∞ μ (Icc α β))
    (hA : ∀ α β : ℝ, l < α → β < R → ContDiffOn ℝ ∞ A (Icc α β))
    (hpos : ∀ r ∈ Ioo l R, μ r ≠ 0)
    (hU : ∀ r ∈ Ioo l R, HasDerivAt U (spectralFluxField ell (μ r) (A r) c ζ r (U r)) r) :
    ContDiffOn ℝ ∞ U (Ioo l R) := by
  intro r hr
  let α := (l+r)/2
  let β := (r+R)/2
  have hα : l < α := by dsimp [α] <;> linarith [hr.1]
  have hβ : β < R := by dsimp [β] <;> linarith [hr.2]
  have har : α < r := by dsimp [α] <;> linarith [hr.1]
  have hrb : r < β := by dsimp [β] <;> linarith [hr.2]
  have hs : Icc α β ⊆ Ioo l R := fun x hx => ⟨hα.trans_le hx.1,hx.2.trans_lt hβ⟩
  have hc : ContDiffOn ℝ ∞ U (Icc α β) := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (f := fun x V => spectralFluxField ell (μ x) (A x) c ζ x V)
      (u := (univ : Set E₄))
    · exact spectralFluxField_contDiffOn ell μ A c ζ (Icc α β)
        (hμ α β hα hβ) (hA α β hα hβ)
        (fun x hx => hpos x (hs hx)) (fun x hx => (hl.trans (hs hx).1).ne')
    · exact fun x hx => (hU x (hs hx)).hasDerivWithinAt
    · exact fun _ _ => mem_univ _
  exact (hc.contDiffAt (Icc_mem_nhds har hrb)).contDiffWithinAt

theorem radialMatchedFreeFlux_contDiffOn (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (ζ : ℂ) (U : ℝ → E₄)
    (hU : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U r)) r) :
    ContDiffOn ℝ ∞ U (Ioo (radialShootingR (profileMatchingParameter z)) R) := by
  apply spectralFluxSolution_contDiffOn ell _ _ 6 ζ _ R
    (lt_of_lt_of_le (by norm_num) (radialShooting_geometry (profileMatchingParameter z)).2.1) U
    _ _ _ hU
  · intro α β hα _
    exact (radialMatchedFreeMass_contDiffOn_matched z hz₁ hz).mono
      (fun _ hr => hα.trans_le hr.1)
  · intro α β hα _
    exact radialMatchedFreeTransport_contDiffOn_matched z hz₁ hz hc α β hα
  · intro r hr
    exact (radialMatchedFreeMass_pos z r
      (le_trans (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr.1.le)).ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainCircular
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Both circular weighted fluxes are consequences of the actual four-coordinate ODE. -/

open Set Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFluxChainCircularValue_hasDerivAt (ell : ℕ) (σ ζ : ℂ)
    (μ A : ℝ → ℝ) (U₀ U : ℝ → E₄) (r : ℝ)
    (hU : HasDerivAt U (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) +
      spectralFluxFieldSlope (μ r) r (U₀ r)) r) :
    HasDerivAt (spectralFluxCircularValue σ U)
      (((U r).2.1/(r : ℂ)^11+(A r : ℂ)*(U r).1.2)/(μ r : ℂ)+
        σ*Complex.I*(((U r).2.2/(r : ℂ)^11-(A r : ℂ)*(U r).1.1)/(μ r : ℂ))) r := by
  have hf₀ : HasDerivAt (fun t => (U t).1.1)
      (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) + spectralFluxFieldSlope (μ r) r (U₀ r)).1.1 r :=
    hU.fst.fst
  have hg₀ : HasDerivAt (fun t => (U t).1.2)
      (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) + spectralFluxFieldSlope (μ r) r (U₀ r)).1.2 r :=
    hU.fst.snd
  have hf : HasDerivAt (fun t => (U t).1.1)
      (spectralFluxField ell (μ r) (A r) 6 ζ r (U r)).1.1 r := by
    simpa only [Prod.fst_add,spectralFluxFieldSlope,add_zero] using hf₀
  have hg : HasDerivAt (fun t => (U t).1.2)
      (spectralFluxField ell (μ r) (A r) 6 ζ r (U r)).1.2 r := by
    simpa only [Prod.fst_add,Prod.snd_add,spectralFluxFieldSlope,add_zero] using hg₀
  exact hf.add (hg.const_mul (σ*Complex.I))

theorem spectralFluxChainCircular_weighted_eq (ell : ℕ) (σ ζ : ℂ) (hσ : σ^2=1)
    (μ A : ℝ → ℝ) (U₀ U : ℝ → E₄) (r : ℝ) (hr : r ≠ 0) (hμ : μ r ≠ 0)
    (hU : HasDerivAt U (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) +
      spectralFluxFieldSlope (μ r) r (U₀ r)) r) :
    spectralWeightedCircularFlux σ μ A (spectralFluxCircularValue σ U) r=
      spectralFluxCircularCurrent σ U r := by
  rw [spectralWeightedCircularFlux,(spectralFluxChainCircularValue_hasDerivAt ell σ ζ μ A U₀ U r hU).deriv]
  dsimp only [spectralFluxCircularValue,spectralFluxCircularCurrent]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hmC : (μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  field_simp [hrC,hmC]
  ring_nf
  simp only [hσ,Complex.I_sq]
  ring

theorem spectralFluxChainCircularCurrent_hasDerivAt (ell : ℕ) (σ ζ : ℂ) (hσ : σ^2=1)
    (μ A : ℝ → ℝ) (U₀ U : ℝ → E₄) (r : ℝ)
    (hU : HasDerivAt U (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) +
      spectralFluxFieldSlope (μ r) r (U₀ r)) r) :
    HasDerivAt (spectralFluxCircularCurrent σ U)
      ((ell : ℂ)*((ell : ℂ)+10)*(r : ℂ)^9*(μ r : ℂ)*spectralFluxCircularValue σ U r+
        σ*Complex.I*(6-ζ)*(r : ℂ)^11*(μ r : ℂ)*spectralFluxCircularValue σ U r -
        σ*Complex.I*(r : ℂ)^11*(μ r : ℂ)*spectralFluxCircularValue σ U₀ r) r := by
  have hf : HasDerivAt (fun t => (U t).2.1)
      (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) + spectralFluxFieldSlope (μ r) r (U₀ r)).2.1 r :=
    hU.snd.fst
  have hg : HasDerivAt (fun t => (U t).2.2)
      (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) + spectralFluxFieldSlope (μ r) r (U₀ r)).2.2 r :=
    hU.snd.snd
  have hd := hf.add (hg.const_mul (σ*Complex.I))
  apply hd.congr_deriv
  dsimp only [spectralFluxField,spectralFluxFieldSlope,spectralFluxCircularValue,
    Prod.snd_add,Prod.fst_add]
  ring_nf
  simp only [hσ,Complex.I_sq]
  ring

theorem spectralFluxChainCircular_hasDerivAt (ell : ℕ) (σ ζ : ℂ) (hσ : σ^2=1)
    (μ A : ℝ → ℝ) (U₀ U : ℝ → E₄) (l R : ℝ) (hl : 0 < l)
    (hμ : ∀ r ∈ Ioo l R, μ r ≠ 0)
    (hU : ∀ r ∈ Ioo l R,
      HasDerivAt U (spectralFluxField ell (μ r) (A r) 6 ζ r (U r) +
      spectralFluxFieldSlope (μ r) r (U₀ r)) r)
    (r : ℝ) (hr : r ∈ Ioo l R) :
    HasDerivAt (spectralWeightedCircularFlux σ μ A (spectralFluxCircularValue σ U))
      ((ell : ℂ)*((ell : ℂ)+10)*(r : ℂ)^9*(μ r : ℂ)*spectralFluxCircularValue σ U r+
        σ*Complex.I*(6-ζ)*(r : ℂ)^11*(μ r : ℂ)*spectralFluxCircularValue σ U r -
        σ*Complex.I*(r : ℂ)^11*(μ r : ℂ)*spectralFluxCircularValue σ U₀ r) r := by
  have he : spectralWeightedCircularFlux σ μ A (spectralFluxCircularValue σ U) =ᶠ[nhds r]
      spectralFluxCircularCurrent σ U := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact spectralFluxChainCircular_weighted_eq ell σ ζ hσ μ A U₀ U t (hl.trans ht.1).ne'
      (hμ t ht) (hU t ht)
  exact (spectralFluxChainCircularCurrent_hasDerivAt ell σ ζ hσ μ A U₀ U r (hU r hr)).congr_of_eventuallyEq he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainFluxSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smoothness of the inhomogeneous flux ODE follows from the leading solution. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFluxFieldSlope_contDiffOn (μ : ℝ → ℝ) (U₀ : ℝ → E₄) (s : Set ℝ)
    (hμ : ContDiffOn ℝ ∞ μ s) (hU₀ : ContDiffOn ℝ ∞ U₀ s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => spectralFluxFieldSlope (μ p.1) p.1 (U₀ p.1))
      (s ×ˢ univ) := by
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (μ p.1 : ℂ)) (s ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hμ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1))
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => (p.1 : ℂ)^11) (s ×ˢ univ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiff_fst.contDiffOn).pow 11
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => U₀ p.1) (s ×ˢ univ) :=
    hU₀.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact (contDiffOn_const.prodMk contDiffOn_const).prodMk
    (((hr.mul hm).mul hV.fst.snd).prodMk (((hr.neg.mul hm).mul hV.fst.fst)))

theorem spectralFluxChain_contDiffOn (ell : ℕ) (μ A : ℝ → ℝ)
    (c ζ : ℂ) (l R : ℝ) (hl : 0 < l) (U₀ U : ℝ → E₄)
    (hμ : ∀ α β : ℝ, l < α → β < R → ContDiffOn ℝ ∞ μ (Icc α β))
    (hA : ∀ α β : ℝ, l < α → β < R → ContDiffOn ℝ ∞ A (Icc α β))
    (hpos : ∀ r ∈ Ioo l R, μ r ≠ 0) (hU₀ : ContDiffOn ℝ ∞ U₀ (Ioo l R))
    (hU : ∀ r ∈ Ioo l R, HasDerivAt U
      (spectralFluxField ell (μ r) (A r) c ζ r (U r) + spectralFluxFieldSlope (μ r) r (U₀ r)) r) :
    ContDiffOn ℝ ∞ U (Ioo l R) := by
  intro r hr
  let α := (l+r)/2
  let β := (r+R)/2
  have hα : l < α := by dsimp [α] <;> linarith [hr.1]
  have hβ : β < R := by dsimp [β] <;> linarith [hr.2]
  have har : α < r := by dsimp [α] <;> linarith [hr.1]
  have hrb : r < β := by dsimp [β] <;> linarith [hr.2]
  have hs : Icc α β ⊆ Ioo l R := fun x hx => ⟨hα.trans_le hx.1,hx.2.trans_lt hβ⟩
  have hc : ContDiffOn ℝ ∞ U (Icc α β) := by
    apply ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (f := fun x V => spectralFluxField ell (μ x) (A x) c ζ x V +
        spectralFluxFieldSlope (μ x) x (U₀ x)) (u := (univ : Set E₄))
    · exact (spectralFluxField_contDiffOn ell μ A c ζ (Icc α β)
        (hμ α β hα hβ) (hA α β hα hβ)
        (fun x hx => hpos x (hs hx)) (fun x hx => (hl.trans (hs hx).1).ne')).add
          (spectralFluxFieldSlope_contDiffOn μ U₀ (Icc α β) (hμ α β hα hβ) (hU₀.mono hs))
    · exact fun x hx => (hU x (hs hx)).hasDerivWithinAt
    · exact fun _ _ => mem_univ _
  exact (hc.contDiffAt (Icc_mem_nhds har hrb)).contDiffWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcedGauge
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical circular equation obtained from the weighted divergence flux. -/

namespace DefocusingNLS

theorem spectralForcedWeightedCircularEquation (σ ζ η F : ℂ) (μ A : ℝ → ℝ)
    (u : ℝ → ℂ) (r dμ : ℝ) (hr : r ≠ 0)
    (hμ : HasDerivAt μ dμ r)
    (hA : HasDerivAt A (6*μ r-11/r*A r) r)
    (hu : DifferentiableAt ℝ u r) (hDu : DifferentiableAt ℝ (deriv u) r)
    (hF : HasDerivAt (spectralWeightedCircularFlux σ μ A u)
      (η*(r : ℂ)^9*(μ r : ℂ)*u r+
        σ*Complex.I*(6-ζ)*(r : ℂ)^11*(μ r : ℂ)*u r +
        (r : ℂ)^11*(μ r : ℂ)*F) r) :
    (μ r : ℂ)*deriv (deriv u) r+
      (11*(μ r : ℂ)/(r : ℂ)+(dμ : ℂ)+σ*Complex.I*(A r : ℂ))*deriv u r+
      (σ*Complex.I*ζ*(μ r : ℂ)-η*(μ r : ℂ)/(r : ℂ)^2)*u r=(μ r : ℂ)*F := by
  have hd := (((hasDerivAt_id r).ofReal_comp).pow 11).mul
    ((hμ.ofReal_comp.mul hDu.hasDerivAt).add
      ((hA.ofReal_comp.const_mul (σ*Complex.I)).mul hu.hasDerivAt))
  have he := hd.unique hF
  dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.add_apply] at he
  push_cast at he
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  linear_combination (norm := (field_simp [hrC] <;> ring_nf)) (1/(r : ℂ)^11)*he

theorem spectralForcedFreeGaugeJet_hasDerivAt (σ b ζ η F : ℂ) (μ A : ℝ → ℝ)
    (Q u : ℝ → ℂ) (r dμ : ℝ) (hr : r ≠ 0) (hμn : μ r ≠ 0)
    (hμ : HasDerivAt μ dμ r)
    (hA : HasDerivAt A (6*μ r-11/r*A r) r)
    (hQ : DifferentiableAt ℝ Q r) (hDQ : DifferentiableAt ℝ (deriv Q) r)
    (hu : DifferentiableAt ℝ u r) (hDu : DifferentiableAt ℝ (deriv u) r)
    (hQE : deriv (deriv Q) r+(11/(r : ℂ)+σ*Complex.I*(r : ℂ)/2)*deriv Q r+b*Q r=0)
    (hC : ((dμ : ℂ)+σ*Complex.I*(A r : ℂ))*Q r=
      (μ r : ℂ)*(2*deriv Q r+σ*Complex.I*(r : ℂ)/2*Q r))
    (hF : HasDerivAt (spectralWeightedCircularFlux σ μ A u)
      (η*(r : ℂ)^9*(μ r : ℂ)*u r+
        σ*Complex.I*(6-ζ)*(r : ℂ)^11*(μ r : ℂ)*u r +
        (r : ℂ)^11*(μ r : ℂ)*F) r) :
    HasDerivAt (fun t => (Q t*u t,deriv Q t*u t+Q t*deriv u t))
      (deriv Q r*u r+Q r*deriv u r,
       -(11/(r : ℂ)+σ*Complex.I*(r : ℂ)/2)*(deriv Q r*u r+Q r*deriv u r)-
         (b+σ*Complex.I*ζ-η/(r : ℂ)^2)*(Q r*u r) + Q r*F) r := by
  have hU := spectralForcedWeightedCircularEquation σ ζ η F μ A u r dμ hr hμ hA hu hDu hF
  have he : deriv (deriv Q) r*u r+2*deriv Q r*deriv u r+Q r*deriv (deriv u) r+
      (11/(r : ℂ)+σ*Complex.I*(r : ℂ)/2)*(deriv Q r*u r+Q r*deriv u r)+
      (b+σ*Complex.I*ζ-η/(r : ℂ)^2)*(Q r*u r)=Q r*F := by
    apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hμn))
    linear_combination Q r*hU-deriv u r*hC+(μ r : ℂ)*u r*hQE
  apply ((hQ.hasDerivAt.mul hu.hasDerivAt).prodMk
    ((hDQ.hasDerivAt.mul hu.hasDerivAt).add (hQ.hasDerivAt.mul hDu.hasDerivAt))).congr_deriv
  apply Prod.ext
  · rfl
  · dsimp only
    linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxChainGauge
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A parameter chain of the weighted flux ODE becomes the forced physical ODE. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFluxChainGauge_hasDerivAt (ell : ℕ) (σ b ζ : ℂ) (hσ : σ^2=1)
    (μ A : ℝ → ℝ) (Q : ℝ → ℂ) (U₀ U₁ : ℝ → E₄)
    (l R : ℝ) (hl : 0 < l) (r dμ : ℝ) (hr : r ∈ Ioo l R)
    (hμn : ∀ t ∈ Ioo l R, μ t ≠ 0)
    (hU : ∀ t ∈ Ioo l R, HasDerivAt U₁
      (spectralFluxField ell (μ t) (A t) 6 ζ t (U₁ t) + spectralFluxFieldSlope (μ t) t (U₀ t)) t)
    (hUs : ContDiffAt ℝ ∞ U₁ r)
    (hμ : HasDerivAt μ dμ r) (hA : HasDerivAt A (6*μ r-11/r*A r) r)
    (hQ : DifferentiableAt ℝ Q r) (hDQ : DifferentiableAt ℝ (deriv Q) r)
    (hQE : deriv (deriv Q) r+(11/(r : ℂ)+σ*Complex.I*(r : ℂ)/2)*deriv Q r+b*Q r=0)
    (hC : ((dμ : ℂ)+σ*Complex.I*(A r : ℂ))*Q r=
      (μ r : ℂ)*(2*deriv Q r+σ*Complex.I*(r : ℂ)/2*Q r)) :
    HasDerivAt (spectralFluxGaugeJet Q σ U₁)
      (spectralFreePhysicalField σ b ζ ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFluxGaugeJet Q σ U₁ r) +
        (0,-σ*Complex.I*(spectralFluxGaugeJet Q σ U₀ r).1)) r := by
  let V := spectralFluxCircularValue σ U₁
  have hV : ContDiffAt ℝ ∞ V r := hUs.fst.fst.add (contDiffAt_const.mul hUs.fst.snd)
  have hVd := hV.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hDV := (hV.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hF := spectralFluxChainCircular_hasDerivAt ell σ ζ hσ μ A U₀ U₁ l R hl hμn hU r hr
  have hF' : HasDerivAt (spectralWeightedCircularFlux σ μ A V)
      (((ell : ℂ)*((ell : ℂ)+10))*(r : ℂ)^9*(μ r : ℂ)*V r+
        σ*Complex.I*(6-ζ)*(r : ℂ)^11*(μ r : ℂ)*V r+
        (r : ℂ)^11*(μ r : ℂ)*(-σ*Complex.I*spectralFluxCircularValue σ U₀ r)) r := by
    apply hF.congr_deriv
    ring
  have hd := spectralForcedFreeGaugeJet_hasDerivAt σ b ζ ((ell : ℂ)*((ell : ℂ)+10))
    (-σ*Complex.I*spectralFluxCircularValue σ U₀ r) μ A Q V r dμ (hl.trans hr.1).ne'
    (hμn r hr) hμ hA hQ hDQ hVd hDV hQE hC hF'
  apply hd.congr_deriv
  apply Prod.ext
  · simp only [Prod.fst_add,add_zero]
    rfl
  · dsimp only [Prod.snd_add,spectralFreePhysicalField,spectralFluxGaugeJet]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeChainGauge
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual limiting flux system gives the two decoupled free physical equations. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedFreeFluxChain_contDiffOn (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (ζ : ℂ) (U₀ U : ℝ → E₄)
    (hU₀ : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U₀ (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U₀ r)) r)
    (hU : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U r) +
        spectralFluxFieldSlope (radialMatchedFreeMassFunction z r) r (U₀ r)) r) :
    ContDiffOn ℝ ∞ U (Ioo (radialShootingR (profileMatchingParameter z)) R) := by
  apply spectralFluxChain_contDiffOn ell _ _ 6 ζ _ R
    (lt_of_lt_of_le (by norm_num) (radialShooting_geometry (profileMatchingParameter z)).2.1) U₀ U
    _ _ _ (radialMatchedFreeFlux_contDiffOn ell z hz₁ hz hc R ζ U₀ hU₀) hU
  · intro α β hα _
    exact (radialMatchedFreeMass_contDiffOn_matched z hz₁ hz).mono
      (fun _ hr => hα.trans_le hr.1)
  · intro α β hα _
    exact radialMatchedFreeTransport_contDiffOn_matched z hz₁ hz hc α β hα
  · intro r hr
    exact (radialMatchedFreeMass_pos z r
      (le_trans (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr.1.le)).ne'

private theorem fluxChainGauge_at (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (ζ σ : ℂ) (hσ : σ^2=1)
    (U₀ U : ℝ → E₄)
    (hU₀ : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U₀ (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U₀ r)) r)
    (hU : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U r) +
        spectralFluxFieldSlope (radialMatchedFreeMassFunction z r) r (U₀ r)) r)
    (Q : ℝ → ℂ) (r : ℝ) (hr : r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R)
    (hQ : DifferentiableAt ℝ Q r) (hDQ : DifferentiableAt ℝ (deriv Q) r)
    (hQE : deriv (deriv Q) r+(11/(r : ℂ)+σ*Complex.I*(r : ℂ)/2)*deriv Q r+
      (radialShootingB (profileMatchingParameter z) : ℂ)*Q r=0)
    (hC : (((2*(star (radialShootingFreeExterior z r)*deriv (radialShootingFreeExterior z) r).re : ℝ) : ℂ)+
        σ*Complex.I*(radialMatchedFreeTransportFunction z r : ℂ))*Q r=
      (radialMatchedFreeMassFunction z r : ℂ)*(2*deriv Q r+σ*Complex.I*(r : ℂ)/2*Q r)) :
    HasDerivAt (spectralFluxGaugeJet Q σ U)
      (spectralFreePhysicalField σ (radialShootingB (profileMatchingParameter z)) ζ
        ((ell : ℂ)*((ell : ℂ)+10)) r (spectralFluxGaugeJet Q σ U r) + (0,-σ*Complex.I*(spectralFluxGaugeJet Q σ U₀ r).1)) r := by
  have hL : 0 < radialShootingR (profileMatchingParameter z) :=
    lt_of_lt_of_le (by norm_num) (radialShooting_geometry (profileMatchingParameter z)).2.1
  have hr0 := hL.trans hr.1
  have hpos (t : ℝ) (ht : t ∈ Ioo (radialShootingR (profileMatchingParameter z)) R) :
      radialMatchedFreeMassFunction z t ≠ 0 :=
    (radialMatchedFreeMass_pos z t (hL.trans ht.1).le).ne'
  exact spectralFluxChainGauge_hasDerivAt ell σ (radialShootingB (profileMatchingParameter z)) ζ hσ
    (radialMatchedFreeMassFunction z) (radialMatchedFreeTransportFunction z) Q U₀ U _ R hL r
    (2*(star (radialShootingFreeExterior z r)*deriv (radialShootingFreeExterior z) r).re)
    hr hpos hU
    (((radialMatchedFreeFluxChain_contDiffOn ell z hz₁ hz hc R ζ U₀ U hU₀ hU) r hr).contDiffAt
      (isOpen_Ioo.mem_nhds hr))
    (radialMatchedFreeMass_hasDerivAt z hz₁ hz r hr.1)
    (radialMatchedFreeTransport_hasDerivAt z hc r hr0.ne') hQ hDQ hQE hC

theorem radialMatchedFreeFluxChain_gauge_positive (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (ζ : ℂ) (U₀ U : ℝ → E₄)
    (hU₀ : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U₀ (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U₀ r)) r)
    (hU : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U r) +
        spectralFluxFieldSlope (radialMatchedFreeMassFunction z r) r (U₀ r)) r)
    (r : ℝ) (hr : r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R) :
    HasDerivAt (spectralFluxGaugeJet (radialShootingFreeExterior z) 1 U)
      (spectralFreePhysicalField 1 (radialShootingB (profileMatchingParameter z)) ζ
        ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFluxGaugeJet (radialShootingFreeExterior z) 1 U r) +
        (0,-(1 : ℂ)*Complex.I*(spectralFluxGaugeJet (radialShootingFreeExterior z) 1 U₀ r).1)) r := by
  have hr0 : 0 < r := lt_trans
    (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr.1
  apply fluxChainGauge_at ell z hz₁ hz hc R ζ 1 (by simp) U₀ U hU₀ hU _ r hr
    (radialShootingFreeExterior_hasDerivAt z r hr0).differentiableAt
    (radialShootingFreeExterior_hasDerivAt_deriv z r hr0).differentiableAt
  · simpa only [one_mul] using radialShootingFreeExterior_equation z r hr0
  · simpa only [one_mul,Complex.ofReal_div,Complex.ofReal_ofNat,mul_div_assoc] using
      radialMatchedFreeGaugeCoefficient z hz₁ hz hc r hr.1.le

theorem radialMatchedFreeFluxChain_gauge_negative (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (ζ : ℂ) (U₀ U : ℝ → E₄)
    (hU₀ : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U₀ (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U₀ r)) r)
    (hU : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U r) +
        spectralFluxFieldSlope (radialMatchedFreeMassFunction z r) r (U₀ r)) r)
    (r : ℝ) (hr : r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R) :
    HasDerivAt (spectralFluxGaugeJet (fun t => star (radialShootingFreeExterior z t)) (-1) U)
      (spectralFreePhysicalField (-1) (radialShootingB (profileMatchingParameter z)) ζ
        ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFluxGaugeJet (fun t => star (radialShootingFreeExterior z t)) (-1) U r) +
        (0,-(-1 : ℂ)*Complex.I*(spectralFluxGaugeJet (fun t => star (radialShootingFreeExterior z t)) (-1) U₀ r).1)) r := by
  have hr0 : 0 < r := lt_trans
    (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr.1
  apply fluxChainGauge_at ell z hz₁ hz hc R ζ (-1) (by norm_num) U₀ U hU₀ hU _ r hr
    (radialShootingFreeExterior_hasDerivAt z r hr0).star.differentiableAt
  · rw [deriv.star']
    exact (radialShootingFreeExterior_hasDerivAt_deriv z r hr0).star.differentiableAt
  · simpa only [neg_mul,one_mul,sub_eq_add_neg,neg_div] using
      radialShootingFreeConjugate_equation z r hr0
  · simpa only [deriv.star',neg_mul,one_mul,sub_eq_add_neg,neg_div,Complex.ofReal_div,
      Complex.ofReal_ofNat,mul_div_assoc] using
      radialMatchedFreeConjugateGaugeCoefficient z hz₁ hz hc r hr.1.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeGaugeExtension
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical endpoint extensions agree with the interior physical gauge equation. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalGaugePair_eq_flux (Q : ℝ → ℂ) (U : ℝ → E₄) (r : ℝ)
    (hU : DifferentiableAt ℝ U r) :
    spectralPhysicalGaugePair Q (fun t => (U t).1.1) (fun t => (U t).1.2) r=
      (spectralFluxGaugeJet Q 1 U r,spectralFluxGaugeJet (fun t => star (Q t)) (-1) U r) := by
  have hf : DifferentiableAt ℝ (fun t => (U t).1.1) r := hU.fst.fst
  have hg : DifferentiableAt ℝ (fun t => (U t).1.2) r := hU.fst.snd
  have hpfun : spectralFluxCircularValue 1 U=
      (fun t => (U t).1.1)+(fun t => Complex.I*(U t).1.2) := by
    funext t
    simp [spectralFluxCircularValue]
  have hmfun : spectralFluxCircularValue (-1) U=
      (fun t => (U t).1.1)+(fun t => -Complex.I*(U t).1.2) := by
    funext t
    simp [spectralFluxCircularValue]
  have hp : deriv (spectralFluxCircularValue 1 U) r=
      deriv (fun t => (U t).1.1) r+Complex.I*deriv (fun t => (U t).1.2) r := by
    rw [hpfun]
    exact (hf.hasDerivAt.add (hg.hasDerivAt.const_mul Complex.I)).deriv
  have hm : deriv (spectralFluxCircularValue (-1) U) r=
      deriv (fun t => (U t).1.1) r-Complex.I*deriv (fun t => (U t).1.2) r := by
    rw [hmfun]
    simpa only [neg_mul,sub_eq_add_neg] using
      (hf.hasDerivAt.add (hg.hasDerivAt.const_mul (-Complex.I))).deriv
  simp only [spectralPhysicalGaugePair,spectralFluxGaugeJet,hp,hm,deriv.star,
    spectralFluxCircularValue,one_mul,neg_mul,sub_eq_add_neg]

theorem spectralPhysicalGaugePair_congr (Q f g F G : ℝ → ℂ) (r : ℝ)
    (hf : f =ᶠ[nhds r] F) (hg : g =ᶠ[nhds r] G) :
    spectralPhysicalGaugePair Q f g r=spectralPhysicalGaugePair Q F G r := by
  simp only [spectralPhysicalGaugePair,hf.eq_of_nhds,hg.eq_of_nhds,hf.deriv_eq,hg.deriv_eq]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeChainGaugeExtension
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The forced flux equation transfers to the physical C1 extension. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedFreeGaugeExtension_chain_hasDerivAt (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R δ : ℝ)
    (hδ : radialShootingR (profileMatchingParameter z) ≤ δ) (ζ : ℂ) (U₀ U : ℝ → E₄)
    (hU₀ : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U₀ (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U₀ r)) r)
    (hU : ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R,
      HasDerivAt U (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U r)+spectralFluxFieldSlope (radialMatchedFreeMassFunction z r) r (U₀ r)) r)
    (f g : ℝ → ℂ) (hf : EqOn f (fun t => (U t).1.1) (Ioo δ R))
    (hg : EqOn g (fun t => (U t).1.2) (Ioo δ R)) (r : ℝ) (hr : r ∈ Ioo δ R) :
    HasDerivAt (spectralPhysicalGaugePair (radialShootingFreeExterior z) f g)
      (spectralFreePhysicalPairField (radialShootingB (profileMatchingParameter z)) ζ
        ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralPhysicalGaugePair (radialShootingFreeExterior z) f g r) +
        spectralFreeChainSource (spectralPhysicalGaugePair (radialShootingFreeExterior z)
          (fun t => (U₀ t).1.1) (fun t => (U₀ t).1.2) r)) r := by
  have hmem (t : ℝ) (ht : t ∈ Ioo δ R) : t ∈ Ioo (radialShootingR (profileMatchingParameter z)) R :=
    ⟨hδ.trans_lt ht.1,ht.2⟩
  have he : spectralPhysicalGaugePair (radialShootingFreeExterior z) f g =ᶠ[nhds r]
      fun t => (spectralFluxGaugeJet (radialShootingFreeExterior z) 1 U t,
        spectralFluxGaugeJet (fun x => star (radialShootingFreeExterior z x)) (-1) U t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    have hft : f =ᶠ[nhds t] fun x => (U x).1.1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact hf hx
    have hgt : g =ᶠ[nhds t] fun x => (U x).1.2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact hg hx
    rw [spectralPhysicalGaugePair_congr _ _ _ _ _ t hft hgt]
    exact spectralPhysicalGaugePair_eq_flux _ U t (hU t (hmem t ht)).differentiableAt
  have hd := (radialMatchedFreeFluxChain_gauge_positive ell z hz₁ hz hc R ζ U₀ U hU₀ hU r (hmem r hr)).prodMk
    (radialMatchedFreeFluxChain_gauge_negative ell z hz₁ hz hc R ζ U₀ U hU₀ hU r (hmem r hr))
  have hzero := spectralPhysicalGaugePair_eq_flux (radialShootingFreeExterior z) U₀ r
    (hU₀ r (hmem r hr)).differentiableAt
  have heq := he.eq_of_nhds
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [heq,hzero]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreePhysicalPairField,spectralFreeChainSource,
      Prod.fst_add,Prod.snd_add,one_mul,neg_mul,neg_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Equality of the actual limiting operator and its density-based weak form. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedLimitWeakOperator_eq (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R)
    (hw : w.density=radialMatchedFreeMassFunction z)
    (ha : a.density=radialMatchedFreeTransportFunction z)
    (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    radialMatchedLimitWeakOperator ell z hc R hR ζ B=
      spectralLowerOrderOperator ell R hR (spectralRadialWeightMultiplier R w)
        (spectralRadialWeightMultiplier R a) 6 ζ B := by
  have hm := spectralRadialWeightMultiplier_eq_of_density R w
    (spectralContinuousCoefficient R (radialMatchedFreeMassFunction z) hc) hw
  have ht := spectralRadialWeightMultiplier_eq_of_density R a
    (spectralContinuousCoefficient R (radialMatchedFreeTransportFunction z)
      (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc)))) ha
  change spectralLowerOrderOperator ell R hR _ _ 6 ζ B=_
  rw [← hm,← ht]


theorem radialMatchedWeak_equation (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R L : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R)
    (hw : w.density=radialMatchedFreeMassFunction z)
    (ha : a.density=radialMatchedFreeTransportFunction z)
    (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u : SpectralHarmonicPair ell R)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R L,
      spectralHarmonicPairComplexForm ell R w u v=
        inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
          (spectralHarmonicObservation ell R hR u)) v) :
    ∀ v : spectralHarmonicCoreSubspace ell R L,
      spectralHarmonicPairComplexForm ell R w u v=
        inner ℂ (spectralLowerOrderOperator ell R hR
          (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) 6 ζ B
          (spectralHarmonicObservation ell R hR u)) v := by
  intro v
  exact (he v).trans (congrArg
    (fun (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) =>
      inner ℂ (K (spectralHarmonicObservation ell R hR u)) (v : SpectralHarmonicPair ell R))
    (radialMatchedLimitWeakOperator_eq ell z hc R hR w a hw ha ζ B))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakChainExterior
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual weak first chain satisfies the forced physical equation. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_chain_physical_hasDerivAt_oai (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀ u₁ : SpectralHarmonicPair ell R)
    (he₀ : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u₀ v =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u₀)) v)
    (he₁ : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u₁ v =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u₁) +
            spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
              (spectralHarmonicObservation ell R hR u₀)) v) :
    let hR := (radialMatchedCore_radius_pos z).trans hLR
    let Q := radialShootingFreeExterior z
    let X₀ := spectralPhysicalGaugePair Q (spectralHarmonicRepresentative ell R hR u₀.fst)
      (spectralHarmonicRepresentative ell R hR u₀.snd)
    let X₁ := spectralPhysicalGaugePair Q (spectralHarmonicRepresentative ell R hR u₁.fst)
      (spectralHarmonicRepresentative ell R hR u₁.snd)
    ∀ r ∈ Ioo (radialShootingR (profileMatchingParameter z)) R, HasDerivAt X₁
      (spectralFreePhysicalPairField (radialShootingB (profileMatchingParameter z)) ζ
        ((ell : ℂ)*((ell : ℂ)+10)) r (X₁ r) + spectralFreeChainSource (X₀ r)) r := by
  dsimp only at he₀ he₁ ⊢
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let hR := hL.trans hLR
  let a := spectralContinuousCoefficient R (radialMatchedFreeTransportFunction z)
    (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc)))
  have hwc : Continuous w.density := by rw [hw]; exact hc
  have hac : Continuous a.density :=
    continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc))
  have hp (r : ℝ) (hr : 0 ≤ r) : 0 < w.density r := by
    rw [hw]
    exact radialMatchedFreeMass_pos z r hr
  have he₀' := radialMatchedWeak_equation ell z hc R L hR w a hw rfl ζ B u₀ he₀
  have haD : a.density=radialMatchedFreeTransportFunction z := rfl
  let U₀ := spectralFluxState ell R hR w a u₀
  let U₁ := spectralFluxState ell R hR w a u₁
  have hU₀ : ∀ r ∈ Ioo L R, HasDerivAt U₀
      (spectralFluxField ell (radialMatchedFreeMassFunction z r)
        (radialMatchedFreeTransportFunction z r) 6 ζ r (U₀ r)) r := by
    intro r hr
    simpa only [hw,haD] using spectralFluxState_hasDerivAt ell R L hR hL w a u₀ 6 ζ B
      hwc.continuousOn hac.continuousOn (fun t ht => hp t ht.1.le) he₀' r hr
  have hU₁ := radialMatchedWeak_chain_flux_hasDerivAt ell z hc R hLR w hw ζ B B' u₀ u₁ he₁
  exact radialMatchedFreeGaugeExtension_chain_hasDerivAt ell z hz₁ hz hc R L le_rfl ζ U₀ U₁
    hU₀ hU₁ _ _ (fun _ _ => rfl) (fun _ _ => rfl)

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedWeak_chain_physical_hasDerivAt_oai := @OAI.DefocusingNLS.radialMatchedWeak_chain_physical_hasDerivAt_oai
