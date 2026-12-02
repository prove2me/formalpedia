-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedFreePencil_kernel_line
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:43:45.363947+00:00
-- url     : https://prove2.me/submissions/a4a1236e-2337-4fc9-b48e-ded683e41b17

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
import Mathlib.Analysis.Calculus.BumpFunction.Basic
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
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
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011
import Theorems.hex_0a.hex_0a.Thm_OAI_DefocusingNLS_radialMatchedWeak_observation_line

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoerciveRestriction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Restricting a coercive form and its input to a complete closed subspace. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (S : Submodule ℝ E) [CompleteSpace S]

theorem spectralRestrictedInverse_mem (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u) (F : StrongDual ℝ E) :
    spectralRestrictedInverse S B c hc hB F ∈ S :=
  (spectralCoerciveInverse (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB) (spectralRestrictedInput S F)).property

theorem spectralRestrictedInverse_equation (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (F : StrongDual ℝ E) (v : S) : B (spectralRestrictedInverse S B c hc hB F) v=F v :=
  spectralCoerciveInverse_equation (spectralRestrictedForm B S)
    (spectralRestrictedForm_coercive B S c hc hB) (spectralRestrictedInput S F) v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicCoreInverse
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting weighted inverse on the closed core domain. -/

open InnerProductSpace MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicCoreInverse_mem (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) :
    spectralHarmonicCoreInverse ell R l w c hc hcr hca F ∈ spectralHarmonicCoreSubspace ell R l :=
  spectralRestrictedInverse_mem (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca) F

theorem spectralHarmonicCoreInverse_equation (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (v : SpectralHarmonicCore ell R l) :
    spectralHarmonicPairForm ell R w (spectralHarmonicCoreInverse ell R l w c hc hcr hca F) v=F v :=
  spectralRestrictedInverse_equation (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca) F v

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

private theorem compatible_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] (x y : E) :
    (inner ℂ x y).re=inner ℝ x y := by
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) x y).trans
      (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y).symm

theorem spectralHarmonicComplexForm_re (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicEnergy ell R) :
    (spectralHarmonicComplexForm ell R w u v).re=spectralHarmonicForm ell R w u v := by
  simp only [spectralHarmonicComplexForm,Complex.add_re,compatible_re_inner]
  rfl

theorem spectralHarmonicPairComplexForm_re (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicPair ell R) :
    (spectralHarmonicPairComplexForm ell R w u v).re=spectralHarmonicPairForm ell R w u v := by
  simp only [spectralHarmonicPairComplexForm,Complex.add_re,spectralHarmonicComplexForm_re]
  rfl

theorem spectralHarmonicComplexForm_smul_right (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicEnergy ell R) (c : ℂ) :
    spectralHarmonicComplexForm ell R w u (c • v)=c*spectralHarmonicComplexForm ell R w u v := by
  simp only [spectralHarmonicComplexForm,map_smul,inner_smul_right]
  ring

theorem spectralHarmonicPairComplexForm_smul_right (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicPair ell R) (c : ℂ) :
    spectralHarmonicPairComplexForm ell R w u (c • v)=c*spectralHarmonicPairComplexForm ell R w u v := by
  change spectralHarmonicComplexForm ell R w u.fst (c • v.fst)+
    spectralHarmonicComplexForm ell R w u.snd (c • v.snd)=_
  rw [spectralHarmonicComplexForm_smul_right,spectralHarmonicComplexForm_smul_right]
  exact (mul_add _ _ _).symm

theorem spectralHarmonicPairComplexForm_of_real (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v F : SpectralHarmonicPair ell R)
    (h : spectralHarmonicPairForm ell R w u v=inner ℝ F v)
    (hi : spectralHarmonicPairForm ell R w u (Complex.I • v)=inner ℝ F (Complex.I • v)) :
    spectralHarmonicPairComplexForm ell R w u v=inner ℂ F v := by
  apply Complex.ext
  · rw [spectralHarmonicPairComplexForm_re,compatible_re_inner]
    exact h
  · rw [← spectralHarmonicPairComplexForm_re,spectralHarmonicPairComplexForm_smul_right] at hi
    change (Complex.I*spectralHarmonicPairComplexForm ell R w u v).re=
      (inner ℂ F (Complex.I • v)).re at hi
    have hip : inner ℂ F (Complex.I • v)=Complex.I*inner ℂ F v :=
      inner_smul_right F v Complex.I
    rw [hip] at hi
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
      neg_inj] using hi

theorem spectralHarmonicPairInner_re (ell : ℕ) (R : ℝ)
    (u v : SpectralHarmonicPair ell R) : (inner ℂ u v).re=inner ℝ u v :=
  compatible_re_inner u v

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

theorem limitPencil_variational (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : SpectralRadialObservationSpace R) :
    s.limitPencil ell hl hlR K z=z ↔
      ∃ u : SpectralHarmonicPair ell R, u ∈ spectralHarmonicCoreSubspace ell R l ∧
        spectralHarmonicObservation ell R (hl.trans hlR) u=z ∧
        ∀ v : SpectralHarmonicCore ell R l,
          spectralHarmonicPairForm ell R s.limitWeight u v=inner ℝ (K z) v := by
  let F := toDual ℝ (SpectralHarmonicPair ell R) (K z)
  have hobs : s.limitPencil ell hl hlR K z=
      spectralHarmonicObservation ell R (hl.trans hlR) (s.limitInverse ell F) := rfl
  constructor
  · intro h
    refine ⟨s.limitInverse ell F,?_,hobs.symm.trans h,?_⟩
    · exact spectralHarmonicCoreInverse_mem ell R l s.limitWeight s.lower s.lower_pos
        s.limit_radial_lower s.limit_angular_lower F
    · exact fun v => spectralHarmonicCoreInverse_equation ell R l s.limitWeight
        s.lower s.lower_pos s.limit_radial_lower s.limit_angular_lower F v
  · rintro ⟨u,hcore,hu,hv⟩
    have he : u=s.limitInverse ell F :=
      spectralHarmonicCoreInverse_unique ell R l s.limitWeight s.lower s.lower_pos
        s.limit_radial_lower s.limit_angular_lower F u hcore hv
    rw [hobs,← he]
    exact hu

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilComplexEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting compact-pencil equation supplies the full complex weak equation. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicCore_smul_mem (ell : ℕ) (R l : ℝ)
    (u : SpectralHarmonicPair ell R) (hu : u ∈ spectralHarmonicCoreSubspace ell R l)
    (c : ℂ) : c • u ∈ spectralHarmonicCoreSubspace ell R l := by
  rw [spectralHarmonicCore_mem] at hu ⊢
  let V : SpectralHarmonicPair ell R →L[ℂ] SpectralRadialL2 R :=
    ((spectralRadialValue R).comp (spectralHarmonicRadialForget ell R)).comp
      (WithLp.fstL 2 ℂ (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R))
  change (fun r => V (c • u) r) =ᵐ[(radialPressureMeasure R).restrict (Set.Iic l)] 0
  rw [map_smul]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (V u)),hu] with r hs hr
  rw [hs,Pi.smul_apply]
  change V u r=0 at hr
  rw [hr,smul_zero]
  rfl

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitPencil_complex_variational (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : SpectralRadialObservationSpace R) :
    s.limitPencil ell hl hlR K z=z ↔
      ∃ u : SpectralHarmonicPair ell R, u ∈ spectralHarmonicCoreSubspace ell R l ∧
        spectralHarmonicObservation ell R (hl.trans hlR) u=z ∧
        ∀ v : SpectralHarmonicCore ell R l,
          spectralHarmonicPairComplexForm ell R s.limitWeight u v=inner ℂ (K z) v := by
  rw [s.limitPencil_variational ell hl hlR K z]
  constructor
  · rintro ⟨u,hu,hobs,hweak⟩
    refine ⟨u,hu,hobs,fun v => ?_⟩
    apply spectralHarmonicPairComplexForm_of_real
    · exact hweak v
    · exact hweak ⟨Complex.I • (v : SpectralHarmonicPair ell R),
        spectralHarmonicCore_smul_mem ell R l v v.property Complex.I⟩
  · rintro ⟨u,hu,hobs,hweak⟩
    refine ⟨u,hu,hobs,fun v => ?_⟩
    have h := congrArg Complex.re (hweak v)
    simpa only [spectralHarmonicPairComplexForm_re,spectralHarmonicPairInner_re] using h

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactKernelLift
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A kernel vector lifted with its observation already substituted in the
weak equation. Keeping this step separate avoids unfolding the coefficient
operator during the physical reconstruction. -/

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitPencil_kernel_lift (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : SpectralRadialObservationSpace R) (hz : s.limitPencil ell hl hlR K z = z) :
    ∃ u : SpectralHarmonicPair ell R, u ∈ spectralHarmonicCoreSubspace ell R l ∧
      spectralHarmonicObservation ell R (hl.trans hlR) u = z ∧
      ∀ v : SpectralHarmonicCore ell R l,
        spectralHarmonicPairComplexForm ell R s.limitWeight u v =
          inner ℂ (K (spectralHarmonicObservation ell R (hl.trans hlR) u)) v := by
  obtain ⟨u,hu,ho,he⟩ := (s.limitPencil_complex_variational ell hl hlR K z).mp hz
  refine ⟨u,hu,ho,?_⟩
  intro v
  rw [ho]
  exact he v

end DefocusingNLS.SpectralPenaltyFamily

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

theorem radialMatchedFreePencil_kernel_line_oai (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1 = 0) (hz : diskProfile (profileMatchingParameter z) = 0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (s : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z)))
    (hmass : s.limitWeight.density = radialMatchedFreeMassFunction z)
    (ζ : ℂ) (hζ : -(1/32 : ℝ) ≤ ζ.re)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)) ≠ 0)
    (v₀ v : SpectralRadialObservationSpace R) (hv₀ : v₀ ≠ 0)
    (hfix₀ : radialMatchedFreePencil ell z hc R hLR s ζ v₀ = v₀)
    (hfix : radialMatchedFreePencil ell z hc R hLR s ζ v = v) :
    ∃ a : ℂ, v = a • v₀ := by
  let hR := (radialMatchedCore_radius_pos z).trans hLR
  let B : ℂ × ℂ →L[ℂ] ℂ × ℂ := radialMatchedFreeBoundary ell z R ζ
  let K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R :=
    radialMatchedLimitWeakOperator ell z hc R hR ζ B
  change s.limitPencil ell (radialMatchedCore_radius_pos z) hLR K v₀ = v₀ at hfix₀
  change s.limitPencil ell (radialMatchedCore_radius_pos z) hLR K v = v at hfix
  obtain ⟨u₀, hu₀, ho₀, he₀⟩ :=
    s.limitPencil_kernel_lift ell (radialMatchedCore_radius_pos z) hLR K v₀ hfix₀
  obtain ⟨u, hu, ho, he⟩ :=
    s.limitPencil_kernel_lift ell (radialMatchedCore_radius_pos z) hLR K v hfix
  obtain ⟨a, ha⟩ := radialMatchedWeak_observation_line ell z hz₁ hz hc R hLR
    s.limitWeight hmass ζ hζ u₀ u hu₀ hu (by simpa only [ho₀] using hv₀)
    hdet B rfl he₀ he
  exact ⟨a, by simpa only [ho, ho₀] using ha⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedFreePencil_kernel_line_oai := @OAI.DefocusingNLS.radialMatchedFreePencil_kernel_line_oai
