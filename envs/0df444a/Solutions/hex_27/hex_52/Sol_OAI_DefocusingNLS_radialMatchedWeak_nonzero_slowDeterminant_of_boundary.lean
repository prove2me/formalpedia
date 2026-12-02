-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedWeak_nonzero_slowDeterminant_of_boundary
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:17.692156+00:00
-- url     : https://prove2.me/submissions/ab21063e-9731-4041-a694-6e34bb719ae6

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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_46.hex_0b.Thm_OAI_DefocusingNLS_radialMatchedWeak_core
import Theorems.hex_46.hex_d9.Thm_OAI_DefocusingNLS_radialMatchedWeak_physical_core
import Theorems.hex_49.hex_eb.Thm_OAI_DefocusingNLS_radialMatchedWeak_physical_hasDerivAt
import Theorems.hex_70.hex_bf.Thm_OAI_DefocusingNLS_spectralWeakEquation_robin_C1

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

theorem radialMatchedFreeMass_pos (z : ProfileMatchingBall) (r : ℝ) (hr : 0 ≤ r) :
    0 < radialMatchedFreeMassFunction z r :=
  sq_pos_of_pos (norm_pos_iff.mpr
    (radialMatchedFreeProfile_ne_zero (fun n => n) strictMono_id (fun _ => z) z
      tendsto_const_nhds r hr))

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedStateExtension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Endpoint extension and backward uniqueness for continuous four-component ODE states. -/

open Set MeasureTheory
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralClosedState_extension (a b : ℝ) (hab : a < b) (F G : ℝ → E₄)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x) :
    ∃ U : ℝ → E₄, Continuous U ∧
      (∀ x ∈ Icc a b, HasDerivAt U (G x) x) ∧ EqOn U F (Icc a b) := by
  let m := (a+b)/2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith
  let clamp := fun x : ℝ => max a (min b x)
  have hc (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let G₀ := fun x => G (clamp x)
  have hG₀ : Continuous G₀ := hG.comp_continuous (by fun_prop) hc
  let U := fun x => F m+∫ t in m..x, G₀ t
  have hU (x : ℝ) : HasDerivAt U (G₀ x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hG₀.intervalIntegrable m x)
      hG₀.aestronglyMeasurable.stronglyMeasurableAtFilter hG₀.continuousAt).const_add _
  have hUc : Continuous U := continuous_iff_continuousAt.mpr (fun x => (hU x).continuousAt)
  have he : EqOn F U (Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x _ => (hU x).differentiableAt.differentiableWithinAt) _ hm
    · simp only [U,intervalIntegral.integral_same,add_zero]
    · intro x hx
      rw [(hd x hx).deriv,(hU x).deriv]
      exact (congrArg G (hfix x ⟨hx.1.le,hx.2.le⟩)).symm
  refine ⟨U,hUc,fun x hx => ?_,?_⟩
  · simpa only [G₀,hfix x hx] using hU x
  · apply he.symm.of_subset_closure hUc.continuousOn hF Ioo_subset_Icc_self
    rw [closure_Ioo hab.ne]

theorem spectral_zero_on_open_annulus (Z G : ℝ → E₄) (L R B : ℝ) (hLR : L < R)
    (hZ : ContinuousOn Z (Icc L R)) (hG : ContinuousOn G (Icc L R))
    (hD : ∀ r ∈ Ioo L R, HasDerivAt Z (G r) r)
    (hB : ∀ r ∈ Icc L R, ‖G r‖ ≤ B*‖Z r‖)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  obtain ⟨U,hU,hd,he⟩ := spectralClosedState_extension L R hLR Z G hZ hG hD
  have huR : U R=0 := (he ⟨hLR.le,le_rfl⟩).trans hz
  have hu := spectral_zero_on_annulus U G L R B hU.continuousOn hd
    (fun t ht => by rw [he ht]; exact hB t ht) huR r hr
  exact (he hr).symm.trans hu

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeODEUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward propagation of the free physical equation from its outer trace. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreePhysicalPairField_eq (b ζ η : ℂ) (r : ℝ) (Z : E₄) :
    spectralFreePhysicalPairField b ζ η r Z=
      spectralRegularField 11 0 0 (b+Complex.I*ζ-η/(r : ℂ)^2)
        (b-Complex.I*ζ-η/(r : ℂ)^2) r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralRegularField]
  ring

theorem spectralFreePhysicalPairField_sub (b ζ η : ℂ) (r : ℝ) (X Y : E₄) :
    spectralFreePhysicalPairField b ζ η r (X-Y)=
      spectralFreePhysicalPairField b ζ η r X-spectralFreePhysicalPairField b ζ η r Y := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem spectralFree_zero_on_annulus (b ζ η : ℂ) (Z : ℝ → E₄) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (hZ : ContinuousOn Z (Icc L R))
    (hD : ∀ r ∈ Ioo L R, HasDerivAt Z (spectralFreePhysicalPairField b ζ η r (Z r)) r)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  have hn (t : ℝ) (ht : t ∈ Icc L R) : (t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hL.trans_le ht.1).ne'
  have ht : ContinuousOn (fun t : ℝ => (t : ℂ)) (Icc L R) := Complex.continuous_ofReal.continuousOn
  have hk : ContinuousOn (fun t : ℝ => 11/(t : ℂ)) (Icc L R) := continuousOn_const.div ht hn
  have hi : ContinuousOn (fun t : ℝ => Complex.I*(t : ℂ)/2) (Icc L R) := by fun_prop
  have he : ContinuousOn (fun t : ℝ => η/(t : ℂ)^2) (Icc L R) :=
    continuousOn_const.div (ht.pow 2) (fun t ht => pow_ne_zero 2 (hn t ht))
  have hp : ContinuousOn (fun t : ℝ => b+Complex.I*ζ-η/(t : ℂ)^2) (Icc L R) :=
    continuousOn_const.sub he
  have hm : ContinuousOn (fun t : ℝ => b-Complex.I*ζ-η/(t : ℂ)^2) (Icc L R) :=
    continuousOn_const.sub he
  have hG : ContinuousOn (fun t : ℝ => spectralFreePhysicalPairField b ζ η t (Z t)) (Icc L R) := by
    simpa only [spectralFreePhysicalPairField,spectralFreePhysicalField,one_mul,neg_mul,
      neg_neg,sub_eq_add_neg,neg_div,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply] using
      (hZ.fst.snd.prodMk (((hk.add hi).neg.mul hZ.fst.snd).sub (hp.mul hZ.fst.fst))).prodMk
        (hZ.snd.snd.prodMk (((hk.sub hi).neg.mul hZ.snd.snd).sub (hm.mul hZ.snd.fst)))
  have hB : ContinuousOn (fun t : ℝ => spectralRegularFieldBound 11 0 0
      (b+Complex.I*ζ-η/(t : ℂ)^2) (b-Complex.I*ζ-η/(t : ℂ)^2) t) (Icc L R) := by
    exact ((((((continuousOn_const.add (hk.add hi).norm).add (hk.sub hi).norm).add
      continuousOn_const).add continuousOn_const).add hp.norm).add hm.norm)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc L R)).exists_bound_of_continuousOn hB
  apply spectral_zero_on_open_annulus Z _ L R C hLR hZ hG hD _ hz r hr
  intro t ht
  rw [spectralFreePhysicalPairField_eq]
  apply (spectralRegularField_norm 11 0 0 _ _ t (Z t)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hC t ht))

theorem spectralFree_eq_on_annulus (b ζ η : ℂ) (X Y : ℝ → E₄) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (hX : ContinuousOn X (Icc L R)) (hY : ContinuousOn Y (Icc L R))
    (hDX : ∀ r ∈ Ioo L R, HasDerivAt X (spectralFreePhysicalPairField b ζ η r (X r)) r)
    (hDY : ∀ r ∈ Ioo L R, HasDerivAt Y (spectralFreePhysicalPairField b ζ η r (Y r)) r)
    (hXY : X R=Y R) : EqOn X Y (Icc L R) := by
  intro r hr
  apply sub_eq_zero.mp
  exact spectralFree_zero_on_annulus b ζ η (fun t => X t-Y t) L R hL hLR
    (hX.sub hY) (fun t ht => by
      have hd : HasDerivAt (fun s => X s-Y s)
          (spectralFreePhysicalPairField b ζ η t (X t)-spectralFreePhysicalPairField b ζ η t (Y t)) t :=
        (hDX t ht).sub (hDY t ht)
      exact hd.congr_deriv (spectralFreePhysicalPairField_sub b ζ η t (X t) (Y t)).symm)
    (by simp only [hXY,sub_self]) r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHomotopyHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy in the actual spectral variable -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn spectralHomotopyDeterminant

theorem spectralQ_re (ell : ℕ) (h b : ℝ) (z : ℂ) :
    (spectralQ ell h b z).re = z.re + (ell : ℝ) / 2 := by simp [spectralQ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Schwarz conjugation of the actual regularized H integral and its boundary column. -/

open MeasureTheory
namespace DefocusingNLS

theorem star_cpow_of_mem_slit (x q : ℂ) (hx : x ∈ Complex.slitPlane) :
    star (x^q)=(star x)^(star q) := by
  simpa only [Complex.star_def,Complex.conj_conj] using
    (Complex.conj_cpow x (star q) (Complex.slitPlane_arg_ne_pi hx)).symm

theorem regularizedSlowKernel_star (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) (u : ℝ) (hu : 0 < u) :
    star (regularizedSlowKernel q m x u)=regularizedSlowKernel (star q) m (star x) u := by
  have hp := star_cpow_of_mem_slit (u : ℂ) (q-1) (Complex.ofReal_mem_slitPlane.mpr hu)
  have hb := star_cpow_of_mem_slit (1+(u : ℂ)/x) ((m : ℂ)-1-q)
    (one_add_real_div_mem_slitPlane_of_slit x hx hu.le)
  simp only [regularizedSlowKernel,regularizingBracket,star_mul,star_sub,star_one,hp,hb]
  simp only [star_natCast,star_one,star_add,star_div₀,Complex.star_def,
    Complex.conj_ofReal,← Complex.exp_conj,map_neg]
  ring

theorem regularizedSlowSolution_star (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) :
    star (regularizedSlowSolution q m x)=regularizedSlowSolution (star q) m (star x) := by
  have hi : star (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u)=
      ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel (star q) m (star x) u := by
    rw [Complex.star_def,← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact regularizedSlowKernel_star q m x hx u hu
  simp only [regularizedSlowSolution,star_mul,star_add,star_one,star_inv₀,hi,
    star_cpow_of_mem_slit x (-q) hx,star_neg]
  rw [Complex.star_def,← Complex.Gamma_conj]
  ring

theorem slowBoundaryColumn_star (q : ℂ) (m : ℕ) (s : ℂ)
    (hs : -s ∈ Complex.slitPlane) :
    star (slowBoundaryColumn q m s)=slowBoundaryColumn (star q) m (star s) := by
  ext i
  fin_cases i
  · change star (regularizedSlowSolution q m (-s))=regularizedSlowSolution (star q) m (-star s)
    simpa only [star_neg] using regularizedSlowSolution_star q m (-s) hs
  · change star (q*regularizedSlowSolution (q+1) (m+1) (-s))=
      star q*regularizedSlowSolution (star q+1) (m+1) (-star s)
    rw [star_mul,regularizedSlowSolution_star (q+1) (m+1) (-s) hs]
    simp only [star_add,star_one,star_neg]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing H solution in every angular mode of the free spectral equation. -/

namespace DefocusingNLS

theorem spectralFreeSlowJet_hasDerivAt (q : ℂ) (M : ℕ) (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSlowJet q M)
      ((spectralFreeSlowJet q M t).2,
       -(2*(M : ℂ)-2-4*q+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (spectralFreeSlowJet q M t).2-
        4*q*(q+1-M)*(spectralFreeSlowJet q M t).1) t := by
  have hx := hasDerivAt_radialFreeSlowArgument t
  have hF := (hasDerivAt_normalizedSlowFirst_value q M (radialFreeSlowArgument t) hq
    (radialFreeSlowArgument_mem_slit t)).scomp t hx
  have hFd : HasDerivAt (fun s => normalizedSlowFirst q M (radialFreeSlowArgument s))
      (deriv (normalizedSlowFirst q M) (radialFreeSlowArgument t)*
        (2*radialFreeSlowArgument t)) t := by
    refine ((hasDerivAt_normalizedSlowFirst q M (radialFreeSlowArgument t) hq
      (radialFreeSlowArgument_mem_slit t)).scomp t hx).congr_deriv (Eq.symm ?_)
    · rw [(hasDerivAt_normalizedSlowFirst q M (radialFreeSlowArgument t) hq
        (radialFreeSlowArgument_mem_slit t)).deriv]
      simp only [smul_eq_mul]
      ring
  have hv : HasDerivAt (fun s => normalizedSlowSolution q M (radialFreeSlowArgument s))
      (spectralFreeSlowJet q M t).2 t := by
    exact hF
  have hd := (hx.const_mul 2).mul hFd
  have hK := normalizedSlowSolution_equation q M (radialFreeSlowArgument t) hq
    (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_ne_zero t)
  have hX : Complex.I*(Real.exp (2*t)/2 : ℝ) = -2*radialFreeSlowArgument t := by
    simp only [radialFreeSlowArgument]
    push_cast
    ring
  apply (hv.prodMk hd).congr_deriv
  apply Prod.ext
  · rfl
  · rw [hX]
    dsimp only [spectralFreeSlowJet]
    linear_combination 4*hK

theorem spectralFreeAngularJet_hasDerivAt (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSlowJet q (ell+6))
      ((spectralFreeSlowJet q (ell+6) t).2,
       -(2*((ell : ℂ)-2*q)+10)*(spectralFreeSlowJet q (ell+6) t).2-
        (((ell : ℂ)-2*q)*((ell : ℂ)-2*q+10)-((ell*(ell+10) : ℕ) : ℂ))*
          (spectralFreeSlowJet q (ell+6) t).1-
        Complex.I*(Real.exp (2*t)/2 : ℝ)*(spectralFreeSlowJet q (ell+6) t).2) t := by
  apply (spectralFreeSlowJet_hasDerivAt q (ell+6) hq t).congr_deriv
  apply Prod.ext
  · rfl
  · push_cast
    ring

theorem spectralFreeAngularPhysical_hasDerivAt (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)))
      ((spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r).2,
       -(11/(r : ℂ)+Complex.I*(r : ℂ)/2)*
          (spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r).2-
        (-Complex.I*((ell : ℂ)-2*q)/2-((ell*(ell+10) : ℕ) : ℂ)/(r : ℂ)^2)*
          (spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r).1) r := by
  simpa only [one_mul,mul_one,add_zero,mul_zero,zero_div,neg_mul] using
    spectralPhysicalJet_hasDerivAt 1 ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      (spectralFreeSlowJet q (ell+6)) r hr 0
      (by simpa only [one_mul,add_zero] using spectralFreeAngularJet_hasDerivAt ell q hq (Real.log r))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical free column and the H/H' column used by the certified determinant. -/

namespace DefocusingNLS

theorem spectralFreeAngularPhysical_eq_H_jet (ell : ℕ) (q : ℂ) (r : ℝ) :
    let x := radialFreeSlowArgument (Real.log r)
    let a := Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))*x^q
    spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r=
      (a*regularizedSlowSolution q (ell+6) x,
       a/(r : ℂ)*((ell : ℂ)*regularizedSlowSolution q (ell+6) x+
         2*x*deriv (regularizedSlowSolution q (ell+6)) x)) := by
  dsimp only
  let x := radialFreeSlowArgument (Real.log r)
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero _
  have he : x^(q-1)*x=x^q := by
    calc
      _ = x^(q-1)*x^(1 : ℂ) := by rw [Complex.cpow_one]
      _ = x^((q-1)+1) := (Complex.cpow_add _ _ hx).symm
      _ = _ := by congr 1; ring
  apply Prod.ext
  · dsimp only [spectralPhysicalJet,spectralFreeSlowJet,normalizedSlowSolution]
    ring
  · change Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))/(r : ℂ)*
        (((ell : ℂ)-2*q)*(x^q*regularizedSlowSolution q (ell+6) x)+
          2*x*(q*x^(q-1)*regularizedSlowSolution q (ell+6) x+
            x^q*deriv (regularizedSlowSolution q (ell+6)) x)) = _
    linear_combination 2*Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))/(r : ℂ)*
      q*regularizedSlowSolution q (ell+6) x*he

theorem spectralFreeAngularPhysical_eq_boundaryColumn (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (r : ℝ) :
    let x := radialFreeSlowArgument (Real.log r)
    let a := Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))*x^q
    let u := slowBoundaryColumn q (ell+6) (-x)
    a ≠ 0 ∧
      spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r=
        (a*u 0,a/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1)) := by
  dsimp only
  let x := radialFreeSlowArgument (Real.log r)
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero _
  have hrx : x.re=0 := radialFreeSlowArgument_re _
  have hix : x.im ≠ 0 := by
    intro h
    exact hx (Complex.ext hrx h)
  have hu := slowBoundaryColumn_eq_jet q (ell+6) (-x) hq (by simp [hrx])
    (by simpa only [Complex.neg_im,neg_ne_zero] using hix)
  change _ ≠ 0 ∧ _
  constructor
  · exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hx))
  · rw [spectralFreeAngularPhysical_eq_H_jet]
    rw [hu]
    simp only [neg_neg,Matrix.cons_val_zero,Matrix.cons_val_one]
    apply Prod.ext
    · rfl
    · ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second physical free column has the opposite imaginary H argument. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_star (ν : ℂ) (Y : ℝ → ℂ × ℂ) (r : ℝ) :
    spectralPhysicalJet (star ν) (fun t => star (Y t)) r=star (spectralPhysicalJet ν Y r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalJet,Prod.star_def,star_add,star_mul,star_div₀,
      ← Complex.exp_conj]
  all_goals ring

theorem radialFreeSlowArgument_star (t : ℝ) :
    star (radialFreeSlowArgument t)=-radialFreeSlowArgument t := by
  apply Complex.ext
  · simp [radialFreeSlowArgument_re]
  · simp

theorem spectralFreeSecondPhysical_eq_boundaryColumn (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (r : ℝ) :
    let x := radialFreeSlowArgument (Real.log r)
    let a := star (Complex.exp (((ell : ℂ)-2*star q)*(Real.log r : ℂ))*x^(star q))
    let u := slowBoundaryColumn q (ell+6) x
    a ≠ 0 ∧
      spectralPhysicalJet ((ell : ℂ)-2*q) (fun t => (spectralFreeSecondColumn ell q t).2) r=
        (a*u 0,a/(r : ℂ)*((ell : ℂ)*u 0+2*x*u 1)) := by
  dsimp only
  let x := radialFreeSlowArgument (Real.log r)
  let A := Complex.exp (((ell : ℂ)-2*star q)*(Real.log r : ℂ))*x^(star q)
  let u := slowBoundaryColumn (star q) (ell+6) (-x)
  let v := slowBoundaryColumn q (ell+6) x
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  have hh := spectralFreeAngularPhysical_eq_boundaryColumn ell (star q) hq' r
  have hxs : star x=-x := radialFreeSlowArgument_star _
  have hu := slowBoundaryColumn_star (star q) (ell+6) (-x)
    (by simpa only [neg_neg] using radialFreeSlowArgument_mem_slit (Real.log r))
  have hpar : star ((ell : ℂ)-2*star q)=(ell : ℂ)-2*q := by
    simp [star_sub,star_mul]
    ring
  refine ⟨star_ne_zero.mpr hh.1,?_⟩
  have hu' : star u=v := by
    simpa only [star_star,star_neg,hxs,neg_neg] using hu
  have h0 := congrFun hu' 0
  have h1 := congrFun hu' 1
  change star (u 0)=v 0 at h0
  change star (u 1)=v 1 at h1
  have hrstar : star (r : ℂ)=(r : ℂ) := Complex.conj_ofReal r
  calc
    _ = star (spectralPhysicalJet ((ell : ℂ)-2*star q)
        (spectralFreeSlowJet (star q) (ell+6)) r) := by
      rw [← spectralPhysicalJet_star,hpar]
      rfl
    _ = star (A*u 0,A/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1)) := congrArg star hh.2
    _ = _ := by
      apply Prod.ext
      · change star (A*u 0)=star A*v 0
        rw [star_mul,h0]
        ring
      · change star (A/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1))=
          star A/(r : ℂ)*((ell : ℂ)*v 0+2*x*v 1)
        simp only [star_mul,star_div₀,star_sub,star_natCast,star_ofNat,h0,h1,hxs,hrstar]
        ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeCoreBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constrained free core conditions give exactly the certified H determinant. -/

namespace DefocusingNLS

theorem spectralFreeCoreBoundary_determinant (ell : ℕ) (r : ℝ)
    (x a b : ℂ) (u v : Fin 2 → ℂ) :
    matchingColumnDeterminant
      (spectralFreeCoreBoundary ell r
        ((a*u 0,a/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1)),0))
      (spectralFreeCoreBoundary ell r
        (0,(b*v 0,b/(r : ℂ)*((ell : ℂ)*v 0+2*x*v 1))))=
      (-2*x*a*b/(r : ℂ))*matchingColumnDeterminant u v := by
  simp only [matchingColumnDeterminant,spectralFreeCoreBoundary,
    Matrix.cons_val_zero,Matrix.cons_val_one,Prod.fst_zero,Prod.snd_zero]
  ring

theorem spectralFreeCoreBoundary_H_zero_iff (ell : ℕ) (qp qm : ℂ)
    (hqp : -1 < qp.re) (hqm : -1 < qm.re) (r : ℝ) (hr : 0 < r) :
    let U := spectralPhysicalJet ((ell : ℂ)-2*qp) (spectralFreeSlowJet qp (ell+6)) r
    let V := spectralPhysicalJet ((ell : ℂ)-2*qm)
      (fun t => (spectralFreeSecondColumn ell qm t).2) r
    let x := radialFreeSlowArgument (Real.log r)
    matchingColumnDeterminant (spectralFreeCoreBoundary ell r (U,0))
      (spectralFreeCoreBoundary ell r (0,V))=0 ↔
      matchingColumnDeterminant (slowBoundaryColumn qp (ell+6) (-x))
        (slowBoundaryColumn qm (ell+6) x)=0 := by
  dsimp only
  obtain ⟨ha,hu⟩ := spectralFreeAngularPhysical_eq_boundaryColumn ell qp hqp r
  obtain ⟨hb,hv⟩ := spectralFreeSecondPhysical_eq_boundaryColumn ell qm hqm r
  rw [hu,hv,spectralFreeCoreBoundary_determinant]
  have hfac : -2*radialFreeSlowArgument (Real.log r)*
      (Complex.exp (((ell : ℂ)-2*qp)*(Real.log r : ℂ))*
        radialFreeSlowArgument (Real.log r)^qp)*
      star (Complex.exp (((ell : ℂ)-2*star qm)*(Real.log r : ℂ))*
        radialFreeSlowArgument (Real.log r)^star qm)/(r : ℂ) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (radialFreeSlowArgument_ne_zero _)) ha) hb) (Complex.ofReal_ne_zero.mpr hr.ne')
  exact mul_eq_zero.trans (or_iff_right hfac)

theorem radialFreeSlowArgument_log (r : ℝ) (hr : 0 < r) :
    radialFreeSlowArgument (Real.log r)=-Complex.I*(r^2/4 : ℝ) := by
  have he : Real.exp (2*Real.log r)=r^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hr]
    ring
  rw [radialFreeSlowArgument,he]

theorem spectralFreeCoreBoundary_zero_iff_spectralSlowDeterminant
    (ell : ℕ) (b r : ℝ) (lam : ℂ) (hr : 0 < r)
    (hlam : -(1/32 : ℝ) ≤ lam.re) :
    let qp := spectralQ ell 1 b lam
    let qm := spectralQ ell (-1) b lam
    let U := spectralPhysicalJet ((ell : ℂ)-2*qp) (spectralFreeSlowJet qp (ell+6)) r
    let V := spectralPhysicalJet ((ell : ℂ)-2*qm)
      (fun t => (spectralFreeSecondColumn ell qm t).2) r
    matchingColumnDeterminant (spectralFreeCoreBoundary ell r (U,0))
      (spectralFreeCoreBoundary ell r (0,V))=0 ↔
        spectralSlowDeterminant ell b (r^2/4) lam=0 := by
  have hq (h : ℝ) : -1 < (spectralQ ell h b lam).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have he := spectralFreeCoreBoundary_H_zero_iff ell (spectralQ ell 1 b lam)
    (spectralQ ell (-1) b lam) (hq 1) (hq (-1)) r hr
  simpa only [radialFreeSlowArgument_log r hr,neg_mul,neg_neg,spectralSlowDeterminant] using he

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeRobin
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact passage from the physical two-channel boundary condition to the
profile gauge used by the coercive weak formulation. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralGaugeColumns_det (q : ℂ) (hq : q ≠ 0) :
    spectralValueDet (q,star q) (Complex.I*q,-Complex.I*star q) ≠ 0 := by
  have hs : star q ≠ 0 := star_ne_zero.mpr hq
  change q*(-Complex.I*star q)-star q*(Complex.I*q) ≠ 0
  rw [show q*(-Complex.I*star q)-star q*(Complex.I*q)=
    (-2*Complex.I)*(q*star q) by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (mul_ne_zero hq hs)

theorem spectralGaugeInverse_columns (q : ℂ) (hq : q ≠ 0) (x : ℂ × ℂ) :
    spectralGaugeInverse q (spectralGaugeColumns q x)=x :=
  spectralValueInverse_apply_columns _ _ x (spectralGaugeColumns_det q hq)

theorem spectralGaugeColumns_inverse (q : ℂ) (hq : q ≠ 0) (x : ℂ × ℂ) :
    spectralGaugeColumns q (spectralGaugeInverse q x)=x :=
  spectralTwoColumns_apply_inverse _ _ x (spectralGaugeColumns_det q hq)

theorem spectralGaugeRobin_condition (q dq : ℂ) (hq : q ≠ 0)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x dx : ℂ × ℂ) :
    spectralGaugeColumns q dx+spectralGaugeColumns dq x=M (spectralGaugeColumns q x) ↔
      dx=spectralGaugeRobin q dq M x := by
  constructor
  · intro h
    have he := eq_sub_iff_add_eq.mpr h
    calc
      dx = spectralGaugeInverse q (spectralGaugeColumns q dx) :=
        (spectralGaugeInverse_columns q hq dx).symm
      _ = spectralGaugeInverse q (M (spectralGaugeColumns q x)-spectralGaugeColumns dq x) :=
        congrArg (spectralGaugeInverse q) he
      _ = spectralGaugeRobin q dq M x := rfl
  · intro h
    have he : spectralGaugeColumns q dx=M (spectralGaugeColumns q x)-spectralGaugeColumns dq x := by
      rw [h]
      exact spectralGaugeColumns_inverse q hq _
    exact eq_sub_iff_add_eq.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalGaugePair
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value, slope and core traces of the physical two-channel profile gauge. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalGaugePair_value (Q f g : ℝ → ℂ) (r : ℝ) :
    spectralPhysicalValueMap (spectralPhysicalGaugePair Q f g r)=
      spectralGaugeColumns (Q r) (f r,g r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalValueMap,spectralPhysicalGaugePair,spectralGaugeColumns,
      spectralTwoColumns] <;> ring

theorem spectralPhysicalGaugePair_slope (Q f g : ℝ → ℂ) (r : ℝ) :
    spectralPhysicalDerivativeMap (spectralPhysicalGaugePair Q f g r)=
      spectralGaugeColumns (Q r) (deriv f r,deriv g r)+
        spectralGaugeColumns (deriv Q r) (f r,g r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalDerivativeMap,spectralPhysicalGaugePair,spectralGaugeColumns,
      spectralTwoColumns] <;> ring

theorem spectralPhysicalGaugePair_continuousOn (Q f g : ℝ → ℂ) (s : Set ℝ)
    (hQ : ContinuousOn Q s) (hDQ : ContinuousOn (deriv Q) s)
    (hf : ContinuousOn f s) (hDf : ContinuousOn (deriv f) s)
    (hg : ContinuousOn g s) (hDg : ContinuousOn (deriv g) s) :
    ContinuousOn (spectralPhysicalGaugePair Q f g) s := by
  unfold spectralPhysicalGaugePair
  fun_prop

theorem spectralPhysicalGaugePair_robin (Q f g : ℝ → ℂ) (r : ℝ)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : spectralGaugeColumns (Q r) (deriv f r,deriv g r)+
      spectralGaugeColumns (deriv Q r) (f r,g r)=M (spectralGaugeColumns (Q r) (f r,g r))) :
    spectralPhysicalDerivativeMap (spectralPhysicalGaugePair Q f g r)=
      M (spectralPhysicalValueMap (spectralPhysicalGaugePair Q f g r)) := by
  rw [spectralPhysicalGaugePair_slope,spectralPhysicalGaugePair_value]
  exact hB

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

theorem spectralPhysicalGaugePair_congr (Q f g F G : ℝ → ℂ) (r : ℝ)
    (hf : f =ᶠ[nhds r] F) (hg : g =ᶠ[nhds r] G) :
    spectralPhysicalGaugePair Q f g r=spectralPhysicalGaugePair Q F G r := by
  simp only [spectralPhysicalGaugePair,hf.eq_of_nhds,hg.eq_of_nhds,hf.deriv_eq,hg.deriv_eq]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeCollarUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A free physical solution is determined on the whole exterior by any terminal collar. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFree_eq_on_open_of_collar (b ζ η : ℂ) (X Y : ℝ → E₄)
    (L δ R : ℝ) (hL : 0 < L) (_hLδ : L < δ) (hδR : δ < R)
    (hX : ∀ r ∈ Ioo L R, HasDerivAt X (spectralFreePhysicalPairField b ζ η r (X r)) r)
    (hY : ∀ r ∈ Ioo L R, HasDerivAt Y (spectralFreePhysicalPairField b ζ η r (Y r)) r)
    (he : EqOn X Y (Ioo δ R)) : EqOn X Y (Ioo L R) := by
  intro r hr
  by_cases hδr : δ < r
  · exact he ⟨hδr,hr.2⟩
  · let t := (δ+R)/2
    have hδt : δ < t := by dsimp [t] <;> linarith
    have htR : t < R := by dsimp [t] <;> linarith
    have hrt : r < t := (le_of_not_gt hδr).trans_lt hδt
    have hsub : Icc r t ⊆ Ioo L R := fun x hx =>
      ⟨hr.1.trans_le hx.1,hx.2.trans_lt htR⟩
    have hXc : ContinuousOn X (Icc r t) := fun x hx =>
      (hX x (hsub hx)).continuousAt.continuousWithinAt
    have hYc : ContinuousOn Y (Icc r t) := fun x hx =>
      (hY x (hsub hx)).continuousAt.continuousWithinAt
    exact spectralFree_eq_on_annulus b ζ η X Y r t (hL.trans hr.1) hrt hXc hYc
      (fun x hx => hX x (hsub ⟨hx.1.le,hx.2.le⟩))
      (fun x hx => hY x (hsub ⟨hx.1.le,hx.2.le⟩))
      (he ⟨hδt,htR⟩) ⟨le_rfl,hrt.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalBasis
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified H columns solve exactly the physical free system. -/

namespace DefocusingNLS

theorem spectralFreeNegativePhysical_eq (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) :
    spectralFreeNegativePhysical ell b ζ r=
      (0,spectralPhysicalJet ((ell : ℂ)-2*spectralQ ell (-1) b ζ)
        (fun t => (spectralFreeSecondColumn ell (spectralQ ell (-1) b ζ) t).2) r) := by
  unfold spectralFreeNegativePhysical
  rw [← spectralPhysicalJet_star]
  congr 2
  simp

theorem spectralFreePositivePhysical_hasDerivAt (ell : ℕ) (b : ℝ) (ζ : ℂ)
    (hζ : -(1/32 : ℝ) ≤ ζ.re) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralFreePositivePhysical ell b ζ)
      (spectralFreePhysicalPairField b ζ ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFreePositivePhysical ell b ζ r)) r := by
  have hq : -1 < (spectralQ ell 1 b ζ).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have he : -Complex.I*((ell : ℂ)-2*spectralQ ell 1 b ζ)/2=(b : ℂ)+Complex.I*ζ := by
    unfold spectralQ
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hd := (spectralFreeAngularPhysical_hasDerivAt ell (spectralQ ell 1 b ζ) hq r hr).prodMk
    (hasDerivAt_const r (0 : ℂ × ℂ))
  apply hd.congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreePositivePhysical,
      one_mul,he]
    push_cast
    ring
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreePositivePhysical]
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreePositivePhysical]

theorem spectralFreeNegativePhysical_hasDerivAt (ell : ℕ) (b : ℝ) (ζ : ℂ)
    (hζ : -(1/32 : ℝ) ≤ ζ.re) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralFreeNegativePhysical ell b ζ)
      (spectralFreePhysicalPairField b ζ ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFreeNegativePhysical ell b ζ r)) r := by
  have hq : -1 < (star (spectralQ ell (-1) b ζ)).re := by
    simp only [Complex.star_def,Complex.conj_re,spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have he : Complex.I*((ell : ℂ)-2*spectralQ ell (-1) b ζ)/2=(b : ℂ)-Complex.I*ζ := by
    unfold spectralQ
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hk : star (11/(r : ℂ)+Complex.I*(r : ℂ)/2)=11/(r : ℂ)-Complex.I*(r : ℂ)/2 := by
    simp [sub_eq_add_neg,neg_div]
  have hc : star (-Complex.I*((ell : ℂ)-2*star (spectralQ ell (-1) b ζ))/2-
      ((ell*(ell+10) : ℕ) : ℂ)/(r : ℂ)^2)=
      (b : ℂ)-Complex.I*ζ-(ell : ℂ)*((ell : ℂ)+10)/(r : ℂ)^2 := by
    calc
      _ = Complex.I*((ell : ℂ)-2*spectralQ ell (-1) b ζ)/2-
          ((ell*(ell+10) : ℕ) : ℂ)/(r : ℂ)^2 := by simp
      _ = _ := by rw [he]; push_cast <;> ring
  have hd := (hasDerivAt_const r (0 : ℂ × ℂ)).prodMk
    (spectralFreeAngularPhysical_hasDerivAt ell (star (spectralQ ell (-1) b ζ)) hq r hr).star
  apply hd.congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeNegativePhysical]
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeNegativePhysical]
  · rfl
  · dsimp only [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeNegativePhysical,
      Prod.star_def]
    rw [star_sub,star_mul,star_mul,star_neg,hk,hc]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeRobinPropagation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Propagation of the outer outgoing Robin plane through the free radial equation. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreePhysicalPairField_smul (b ζ η : ℂ) (r : ℝ) (c : ℂ) (X : E₄) :
    spectralFreePhysicalPairField b ζ η r (c • X)=c • spectralFreePhysicalPairField b ζ η r X := by
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · change -(11/(r : ℂ)+1*Complex.I*(r : ℂ)/2)*(c*X.1.2)-
        (b+1*Complex.I*ζ-η/(r : ℂ)^2)*(c*X.1.1)=
      c*(-(11/(r : ℂ)+1*Complex.I*(r : ℂ)/2)*X.1.2-
        (b+1*Complex.I*ζ-η/(r : ℂ)^2)*X.1.1)
    ring
  · rfl
  · change -(11/(r : ℂ)+(-1)*Complex.I*(r : ℂ)/2)*(c*X.2.2)-
        (b+(-1)*Complex.I*ζ-η/(r : ℂ)^2)*(c*X.2.1)=
      c*(-(11/(r : ℂ)+(-1)*Complex.I*(r : ℂ)/2)*X.2.2-
        (b+(-1)*Complex.I*ζ-η/(r : ℂ)^2)*X.2.1)
    ring

theorem spectralFreePhysicalPairField_add (b ζ η : ℂ) (r : ℝ) (X Y : E₄) :
    spectralFreePhysicalPairField b ζ η r (X+Y)=
      spectralFreePhysicalPairField b ζ η r X+spectralFreePhysicalPairField b ζ η r Y := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,Prod.fst_add,Prod.snd_add] <;> ring

theorem spectralFreeCombination_hasDerivAt (b ζ η : ℂ) (P N : ℝ → E₄)
    (a c : ℂ) (r : ℝ)
    (hP : HasDerivAt P (spectralFreePhysicalPairField b ζ η r (P r)) r)
    (hN : HasDerivAt N (spectralFreePhysicalPairField b ζ η r (N r)) r) :
    HasDerivAt (fun s => a • P s+c • N s)
      (spectralFreePhysicalPairField b ζ η r (a • P r+c • N r)) r := by
  have hd : HasDerivAt (fun s => a • P s+c • N s)
      (a • spectralFreePhysicalPairField b ζ η r (P r)+
        c • spectralFreePhysicalPairField b ζ η r (N r)) r :=
    (hP.const_smul a).add (hN.const_smul c)
  apply hd.congr_deriv
  rw [spectralFreePhysicalPairField_add,spectralFreePhysicalPairField_smul,spectralFreePhysicalPairField_smul]

theorem spectralFreeRobin_propagation_general (b ζ η : ℂ) (P N X : ℝ → E₄)
    (L R : ℝ) (hL : 0 < L) (hLR : L < R)
    (hP : ∀ r ∈ Icc L R, HasDerivAt P (spectralFreePhysicalPairField b ζ η r (P r)) r)
    (hN : ∀ r ∈ Icc L R, HasDerivAt N (spectralFreePhysicalPairField b ζ η r (N r)) r)
    (hX : ContinuousOn X (Icc L R))
    (hD : ∀ r ∈ Ioo L R, HasDerivAt X (spectralFreePhysicalPairField b ζ η r (X r)) r)
    (hdet : spectralValueDet (spectralPhysicalValueMap (P R)) (spectralPhysicalValueMap (N R)) ≠ 0)
    (hB : spectralPhysicalDerivativeMap (X R)=
      spectralJetRobin (P R) (N R) (spectralPhysicalValueMap (X R))) :
    ∃ c : ℂ × ℂ, EqOn X (fun r => c.1 • P r+c.2 • N r) (Icc L R) := by
  obtain ⟨c,hc⟩ := (spectralJetRobin_plane (P R) (N R) (X R) hdet).mp hB
  have hpc : ContinuousOn P (Icc L R) := fun r hr => (hP r hr).continuousAt.continuousWithinAt
  have hnc : ContinuousOn N (Icc L R) := fun r hr => (hN r hr).continuousAt.continuousWithinAt
  have hY : ContinuousOn (fun r => c.1 • P r+c.2 • N r) (Icc L R) :=
    (hpc.const_smul c.1).add (hnc.const_smul c.2)
  have hDY : ∀ r ∈ Ioo L R, HasDerivAt (fun s => c.1 • P s+c.2 • N s)
      (spectralFreePhysicalPairField b ζ η r (c.1 • P r+c.2 • N r)) r :=
    fun r hr => spectralFreeCombination_hasDerivAt b ζ η P N c.1 c.2 r
      (hP r ⟨hr.1.le,hr.2.le⟩) (hN r ⟨hr.1.le,hr.2.le⟩)
  exact ⟨c,spectralFree_eq_on_annulus b ζ η X _ L R hL hLR hX hY hD hDY hc⟩

theorem spectralFreeRobin_propagation (ell : ℕ) (b : ℝ) (ζ : ℂ)
    (hζ : -(1/32 : ℝ) ≤ ζ.re) (X : ℝ → E₄) (L R : ℝ) (hL : 0 < L) (hLR : L < R)
    (hX : ContinuousOn X (Icc L R))
    (hD : ∀ r ∈ Ioo L R,
      HasDerivAt X (spectralFreePhysicalPairField b ζ ((ell : ℂ)*((ell : ℂ)+10)) r (X r)) r)
    (hdet : spectralValueDet (spectralPhysicalValueMap (spectralFreePositivePhysical ell b ζ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell b ζ R)) ≠ 0)
    (hB : spectralPhysicalDerivativeMap (X R)=
      spectralJetRobin (spectralFreePositivePhysical ell b ζ R)
        (spectralFreeNegativePhysical ell b ζ R) (spectralPhysicalValueMap (X R))) :
    ∃ c : ℂ × ℂ, EqOn X (fun r => c.1 • spectralFreePositivePhysical ell b ζ r+
      c.2 • spectralFreeNegativePhysical ell b ζ r) (Icc L R) := by
  exact spectralFreeRobin_propagation_general b ζ ((ell : ℂ)*((ell : ℂ)+10))
    (spectralFreePositivePhysical ell b ζ) (spectralFreeNegativePhysical ell b ζ) X L R hL hLR
    (fun r hr => spectralFreePositivePhysical_hasDerivAt ell b ζ hζ r (hL.trans_le hr.1))
    (fun r hr => spectralFreeNegativePhysical_hasDerivAt ell b ζ hζ r (hL.trans_le hr.1)) hX hD hdet hB

theorem spectralFreeCoreBoundary_linear (ell : ℕ) (r : ℝ) (a b : ℂ) (X Y : E₄) :
    spectralFreeCoreBoundary ell r (a • X+b • Y)=
      a • spectralFreeCoreBoundary ell r X+b • spectralFreeCoreBoundary ell r Y := by
  funext j
  fin_cases j <;>
    simp [spectralFreeCoreBoundary,smul_eq_mul] <;> ring

theorem matchingColumn_coefficients_zero (u v : Fin 2 → ℂ) (a b : ℂ)
    (hd : matchingColumnDeterminant u v ≠ 0) (hz : a • u+b • v=0) : a=0 ∧ b=0 := by
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  change a*u 0+b*v 0=0 at h0
  change a*u 1+b*v 1=0 at h1
  have ha : a*matchingColumnDeterminant u v=0 := by
    unfold matchingColumnDeterminant
    linear_combination v 1*h0-v 0*h1
  have hb : b*matchingColumnDeterminant u v=0 := by
    unfold matchingColumnDeterminant
    linear_combination u 0*h1-u 1*h0
  exact ⟨(mul_eq_zero.mp ha).resolve_right hd,(mul_eq_zero.mp hb).resolve_right hd⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The source of the scalar flux equation is continuous through the finite endpoint. -/

open Set
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_continuousOn_closed (ell : ℕ) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a) (u : SpectralHarmonicEnergy ell R) :
    ContinuousOn (spectralHarmonicRepresentative ell R hR u) (Icc a R) :=
  spectralRadialRepresentative_continuousOn R a hR ha (spectralHarmonicRadialForget ell R u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRepresentativeTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius representative agrees with the completed outer trace. -/

namespace DefocusingNLS

theorem spectralRadialRepresentative_trace (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    spectralRadialRepresentative R hR u R=spectralRadialTrace R hR u := by
  have hnorm : ‖spectralPrimitiveKernel R R hR‖^2=0 := by
    simpa only [intervalIntegral.integral_same] using spectralPrimitiveKernel_norm_sq R R hR le_rfl
  have hz : spectralPrimitiveKernel R R hR=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [spectralRadialRepresentative,dite_eq_left hR]
  change spectralRadialTrace R hR u-inner ℂ (spectralPrimitiveKernel R R hR)
    (spectralRadialDerivative R u)=spectralRadialTrace R hR u
  rw [hz,inner_zero_left,sub_zero]

theorem spectralHarmonicRepresentative_trace (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    (spectralHarmonicRepresentative ell R hR u.fst R,
      spectralHarmonicRepresentative ell R hR u.snd R)=spectralHarmonicPairTraces ell R hR u := by
  change (spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.fst) R,
    spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.snd) R)=_
  rw [spectralRadialRepresentative_trace,spectralRadialRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakRobinC1
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual weak equation gives a C1 endpoint extension with opaque boundary data. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_robin_C1 (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (δ : ℝ) (hlδ : radialShootingR (profileMatchingParameter z) < δ) (hδR : δ < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (M B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : B=spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R) M)
    (u : SpectralHarmonicPair ell R)
    (he : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u v=
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u)) v) :
    let hR := (radialMatchedCore_radius_pos z).trans hLR
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      ContinuousOn (deriv f) (Icc δ R) ∧ ContinuousOn (deriv g) (Icc δ R) ∧
      EqOn f (spectralHarmonicRepresentative ell R hR u.fst) (Icc δ R) ∧
      EqOn g (spectralHarmonicRepresentative ell R hR u.snd) (Icc δ R) ∧
      (deriv f R,deriv g R)=M (f R,g R) := by
  let hR := (radialMatchedCore_radius_pos z).trans hLR
  let a := spectralContinuousCoefficient R (radialMatchedFreeTransportFunction z)
    (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc)))
  have hwc : Continuous w.density := by rw [hw]; exact hc
  have hac : Continuous a.density :=
    continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc))
  have hp (r : ℝ) (hr : 0 ≤ r) : 0 < w.density r := by
    rw [hw]
    exact radialMatchedFreeMass_pos z r hr
  have he' := radialMatchedWeak_equation ell z hc R
    (radialShootingR (profileMatchingParameter z)) hR w a hw rfl ζ B u he
  have hb : B=spectralFluxBoundary R (w.density R) (a.density R) M := by
    rw [hw]
    exact hB
  apply spectralWeakEquation_robin_C1 ell R (radialShootingR (profileMatchingParameter z))
    δ hR (radialMatchedCore_radius_pos z) hlδ hδR w a u 6 ζ M
    hwc.continuousOn hac.continuousOn hwc.continuousOn hac.continuousOn
    (fun r hr => hp r hr.1.le)
    (fun r hr => hp r (((radialMatchedCore_radius_pos z).trans hlδ).le.trans hr.1))
  rw [← hb]
  exact he'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalGaugeTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local equality of scalar representatives transfers their physical gauge derivative. -/

open Set Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalGaugePair_hasDerivAt_of_eqOn (Q f g F G : ℝ → ℂ)
    (s : Set ℝ) (hs : IsOpen s) (hf : EqOn f F s) (hg : EqOn g G s)
    (r : ℝ) (hr : r ∈ s) (A : E₄ → E₄)
    (hD : HasDerivAt (spectralPhysicalGaugePair Q F G)
      (A (spectralPhysicalGaugePair Q F G r)) r) :
    HasDerivAt (spectralPhysicalGaugePair Q f g)
      (A (spectralPhysicalGaugePair Q f g r)) r := by
  have heq : spectralPhysicalGaugePair Q f g =ᶠ[nhds r] spectralPhysicalGaugePair Q F G := by
    filter_upwards [hs.mem_nhds hr] with t ht
    apply spectralPhysicalGaugePair_congr
    · filter_upwards [hs.mem_nhds ht] with x hx
      exact hf hx
    · filter_upwards [hs.mem_nhds ht] with x hx
      exact hg hx
  exact (hD.congr_of_eventuallyEq heq).congr_deriv (congrArg A heq.eq_of_nhds).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual weak limiting equation gives a classical physical solution with its outer Robin trace. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_physical_extension_of_boundary (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (δ : ℝ) (hlδ : radialShootingR (profileMatchingParameter z) < δ) (hδR : δ < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (M B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hBoundary : B=spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R)
      (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R) M))
    (u : SpectralHarmonicPair ell R)
    (he : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u v=
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u)) v) :
    let hR := (radialMatchedCore_radius_pos z).trans hLR
    let Q := radialShootingFreeExterior z
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      ContinuousOn (deriv f) (Icc δ R) ∧ ContinuousOn (deriv g) (Icc δ R) ∧
      EqOn f (spectralHarmonicRepresentative ell R hR u.fst) (Icc δ R) ∧
      EqOn g (spectralHarmonicRepresentative ell R hR u.snd) (Icc δ R) ∧
      ContinuousOn (spectralPhysicalGaugePair Q f g) (Icc δ R) ∧
      (∀ r ∈ Ioo δ R, HasDerivAt (spectralPhysicalGaugePair Q f g)
        (spectralFreePhysicalPairField (radialShootingB (profileMatchingParameter z)) ζ
          ((ell : ℂ)*((ell : ℂ)+10)) r (spectralPhysicalGaugePair Q f g r)) r) ∧
      spectralPhysicalDerivativeMap (spectralPhysicalGaugePair Q f g R)=
        M (spectralPhysicalValueMap (spectralPhysicalGaugePair Q f g R)) := by
  dsimp only at he ⊢
  let hR := (radialMatchedCore_radius_pos z).trans hLR
  let Q := radialShootingFreeExterior z
  obtain ⟨f,g,hf,hg,hdf,hdg,hef,heg,hRobin⟩ := radialMatchedWeak_robin_C1 ell z hc R hLR
    δ hlδ hδR w hw ζ (spectralGaugeRobin (Q R) (deriv Q R) M) B hBoundary u he
  have hQc : ContinuousOn Q (Icc δ R) :=
    (radialShootingFreeExterior_contDiffOn z).continuousOn.mono
      (fun r hr => ((radialMatchedCore_radius_pos z).trans hlδ).trans_le hr.1)
  have hDQ : ContinuousOn (deriv Q) (Icc δ R) := fun r hr =>
    (radialShootingFreeExterior_hasDerivAt_deriv z r
      (((radialMatchedCore_radius_pos z).trans hlδ).trans_le hr.1)).continuousAt.continuousWithinAt
  have hD := radialMatchedWeak_physical_hasDerivAt ell z hz₁ hz hc R hLR w hw ζ B u he
  refine ⟨f,g,hf,hg,hdf,hdg,hef,heg,
    spectralPhysicalGaugePair_continuousOn Q f g _ hQc hDQ hf.continuousOn hdf hg.continuousOn hdg,
    ?_,?_⟩
  · intro r hr
    exact spectralPhysicalGaugePair_hasDerivAt_of_eqOn Q f g _ _ (Ioo δ R) isOpen_Ioo
      (fun t ht => hef ⟨ht.1.le,ht.2.le⟩) (fun t ht => heg ⟨ht.1.le,ht.2.le⟩) r hr
      (spectralFreePhysicalPairField (radialShootingB (profileMatchingParameter z)) ζ
        ((ell : ℂ)*((ell : ℂ)+10)) r) (hD r ⟨hlδ.trans hr.1,hr.2⟩)
  · apply spectralPhysicalGaugePair_robin
    exact (spectralGaugeRobin_condition (Q R) (deriv Q R)
      (radialShootingFreeExterior_ne_zero z R hLR.le) M (f R,g R) (deriv f R,deriv g R)).mpr hRobin

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFreeRepresentation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A limiting weak kernel belongs to the exact outgoing H-column span. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_free_representation_of_boundary (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (hζ : -(1/32 : ℝ) ≤ ζ.re) (u : SpectralHarmonicPair ell R)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)) ≠ 0)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hBoundary : B=spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R)
      (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R)
        (spectralJetRobin
          (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)
          (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))))
    (he : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u v=
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u)) v) :
    let hR := (radialMatchedCore_radius_pos z).trans hLR
    ∃ c : ℂ × ℂ, EqOn
      (spectralPhysicalGaugePair (radialShootingFreeExterior z)
        (spectralHarmonicRepresentative ell R hR u.fst)
        (spectralHarmonicRepresentative ell R hR u.snd))
      (fun r => c.1 • spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ r+
        c.2 • spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ r)
      (Ioo (radialShootingR (profileMatchingParameter z)) R) := by
  dsimp only at he ⊢
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let hR := hL.trans hLR
  let δ := (L+R)/2
  have hlδ : L < δ := by dsimp [δ] <;> linarith
  have hδR : δ < R := by dsimp [δ] <;> linarith
  let b := radialShootingB (profileMatchingParameter z)
  let Q := radialShootingFreeExterior z
  let M := spectralJetRobin (spectralFreePositivePhysical ell b ζ R)
    (spectralFreeNegativePhysical ell b ζ R)
  let F := spectralHarmonicRepresentative ell R hR u.fst
  let G := spectralHarmonicRepresentative ell R hR u.snd
  let X := spectralPhysicalGaugePair Q F G
  obtain ⟨f,g,_,_,_,_,hef,heg,hX,hD,hB⟩ :=
    radialMatchedWeak_physical_extension_of_boundary ell z hz₁ hz hc R hLR δ hlδ hδR w hw ζ M B hBoundary u he
  obtain ⟨c,hcoeff⟩ := spectralFreeRobin_propagation ell b ζ hζ
    (spectralPhysicalGaugePair Q f g) δ R (hL.trans hlδ) hδR hX hD hdet hB
  have hec : EqOn X (fun r => c.1 • spectralFreePositivePhysical ell b ζ r+
      c.2 • spectralFreeNegativePhysical ell b ζ r) (Ioo δ R) := by
    intro r hr
    have hf : f =ᶠ[nhds r] F := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact hef ⟨ht.1.le,ht.2.le⟩
    have hg : g =ᶠ[nhds r] G := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      exact heg ⟨ht.1.le,ht.2.le⟩
    exact (spectralPhysicalGaugePair_congr Q f g F G r hf hg).symm.trans
      (hcoeff ⟨hr.1.le,hr.2.le⟩)
  have hDX := radialMatchedWeak_physical_hasDerivAt ell z hz₁ hz hc R hLR w hw ζ B u he
  have hDY : ∀ r ∈ Ioo L R, HasDerivAt
      (fun r => c.1 • spectralFreePositivePhysical ell b ζ r+
        c.2 • spectralFreeNegativePhysical ell b ζ r)
      (spectralFreePhysicalPairField b ζ ((ell : ℂ)*((ell : ℂ)+10)) r
        (c.1 • spectralFreePositivePhysical ell b ζ r+
          c.2 • spectralFreeNegativePhysical ell b ζ r)) r := by
    intro r hr
    exact spectralFreeCombination_hasDerivAt b ζ ((ell : ℂ)*((ell : ℂ)+10)) _ _ c.1 c.2 r
      (spectralFreePositivePhysical_hasDerivAt ell b ζ hζ r (hL.trans hr.1))
      (spectralFreeNegativePhysical_hasDerivAt ell b ζ hζ r (hL.trans hr.1))
  exact ⟨c,spectralFree_eq_on_open_of_collar b ζ ((ell : ℂ)*((ell : ℂ)+10)) X _
    L δ R hL hlδ hδR hDX hDY hec⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservationZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing positive-radius representatives annihilate the compact observation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicValue_zero_of_representative (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R)
    (hu : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=0) :
    spectralHarmonicValue ell R u=0 := by
  apply Lp.ext
  filter_upwards [spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u),
    radialPressureMeasure_ae_positive R, Lp.coeFn_zero ℂ 2 (radialPressureMeasure R)] with r hr hp hz
  change spectralRadialValue R (spectralHarmonicRadialForget ell R u) r=_
  rw [← hr]
  exact (hu r hp).trans hz.symm

theorem spectralHarmonicObservation_coordinates (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    spectralHarmonicObservation ell R hR u=
      ((spectralHarmonicValue ell R u.fst,spectralHarmonicValue ell R u.snd),
        (spectralHarmonicRepresentative ell R hR u.fst R,
          spectralHarmonicRepresentative ell R hR u.snd R)) := by
  rw [spectralHarmonicRepresentative_trace]
  rfl

theorem spectralHarmonicObservation_zero_of_representatives (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=0)
    (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=0) :
    spectralHarmonicObservation ell R hR u=0 := by
  rw [spectralHarmonicObservation_coordinates,
    spectralHarmonicValue_zero_of_representative ell R hR u.fst hf,
    spectralHarmonicValue_zero_of_representative ell R hR u.snd hg,
    hf R ⟨hR,le_rfl⟩,hg R ⟨hR,le_rfl⟩]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero weak observation cannot vanish in the exterior physical gauge. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalGaugePair_values_zero (Q f g : ℝ → ℂ) (r : ℝ)
    (hQ : Q r ≠ 0) (hz : spectralPhysicalGaugePair Q f g r=0) : f r=0 ∧ g r=0 := by
  have hp := congrArg (fun v : (ℂ × ℂ) × (ℂ × ℂ) => v.1.1) hz
  have hm := congrArg (fun v : (ℂ × ℂ) × (ℂ × ℂ) => v.2.1) hz
  change Q r*(f r+Complex.I*g r)=0 at hp
  change star (Q r)*(f r-Complex.I*g r)=0 at hm
  have ha := (mul_eq_zero.mp hp).resolve_left hQ
  have hb := (mul_eq_zero.mp hm).resolve_left (star_ne_zero.mpr hQ)
  have hf : f r=0 := by linear_combination ha/2+hb/2
  have hg : Complex.I*g r=0 := by linear_combination ha/2-hb/2
  exact ⟨hf,(mul_eq_zero.mp hg).resolve_left Complex.I_ne_zero⟩

theorem spectralHarmonicObservation_zero_of_exterior_gauge (ell : ℕ) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (u : SpectralHarmonicPair ell R) (Q : ℝ → ℂ)
    (hQ : ∀ r ∈ Ioo L R, Q r ≠ 0)
    (hf : ∀ r ∈ Ioc 0 L,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r=0)
    (C : ℂ) (hg : ∀ r ∈ Ioc 0 L,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r=C*(r : ℂ)^ell)
    (he : ∀ r ∈ Ioo L R, spectralPhysicalGaugePair Q
      (spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst)
      (spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd) r=0) :
    spectralHarmonicObservation ell R (hL.trans hLR) u=0 := by
  let f := spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst
  let g := spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd
  have hz (r : ℝ) (hr : r ∈ Ioo L R) : f r=0 ∧ g r=0 :=
    spectralPhysicalGaugePair_values_zero Q f g r (hQ r hr) (he r hr)
  have hfc : ContinuousOn f (Icc L R) :=
    spectralHarmonicRepresentative_continuousOn_closed ell R L (hL.trans hLR) hL u.fst
  have hgc : ContinuousOn g (Icc L R) :=
    spectralHarmonicRepresentative_continuousOn_closed ell R L (hL.trans hLR) hL u.snd
  have hcl : Icc L R ⊆ closure (Ioo L R) := by rw [closure_Ioo hLR.ne]
  have hF : EqOn f 0 (Icc L R) :=
    (show EqOn f 0 (Ioo L R) from fun r hr => (hz r hr).1).of_subset_closure
      hfc continuousOn_const Ioo_subset_Icc_self hcl
  have hG : EqOn g 0 (Icc L R) :=
    (show EqOn g 0 (Ioo L R) from fun r hr => (hz r hr).2).of_subset_closure
      hgc continuousOn_const Ioo_subset_Icc_self hcl
  have hC : C=0 := by
    have hc : C*(L : ℂ)^ell=0 := (hg L ⟨hL,le_rfl⟩).symm.trans (hG ⟨le_rfl,hLR.le⟩)
    exact (mul_eq_zero.mp hc).resolve_right
      (pow_ne_zero ell (Complex.ofReal_ne_zero.mpr hL.ne'))
  apply spectralHarmonicObservation_zero_of_representatives
  · intro r hr
    by_cases hrl : r ≤ L
    · exact hf r ⟨hr.1,hrl⟩
    · exact hF ⟨(lt_of_not_ge hrl).le,hr.2⟩
  · intro r hr
    by_cases hrl : r ≤ L
    · rw [hg r ⟨hr.1,hrl⟩,hC,zero_mul]
    · exact hG ⟨(lt_of_not_ge hrl).le,hr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakDeterminant
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero limiting pencil kernel forces a zero of the certified free determinant. -/

open Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedWeak_nonzero_slowDeterminant_of_boundary_oai (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (hζ : -(1/32 : ℝ) ≤ ζ.re) (u : SpectralHarmonicPair ell R)
    (hu : u ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hne : spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) u ≠ 0)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)) ≠ 0)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hBoundary : B=spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R)
      (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R)
        (spectralJetRobin
          (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)
          (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))))
    (he : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u v=
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u)) v) :
    spectralSlowDeterminant ell (radialShootingB (profileMatchingParameter z))
      ((radialShootingR (profileMatchingParameter z))^2/4) ζ=0 := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let hR := hL.trans hLR
  let b := radialShootingB (profileMatchingParameter z)
  let Q := radialShootingFreeExterior z
  obtain ⟨c,hrep⟩ := radialMatchedWeak_free_representation_of_boundary ell z hz₁ hz hc R hLR w hw ζ hζ u hdet B hBoundary he
  let Y : ℝ → E₄ := fun r => c.1 • spectralFreePositivePhysical ell b ζ r+
    c.2 • spectralFreeNegativePhysical ell b ζ r
  have hY : ContinuousOn Y (Ico L R) := by
    intro r hr
    have hd := spectralFreeCombination_hasDerivAt b ζ ((ell : ℂ)*((ell : ℂ)+10))
      (spectralFreePositivePhysical ell b ζ) (spectralFreeNegativePhysical ell b ζ) c.1 c.2 r
      (spectralFreePositivePhysical_hasDerivAt ell b ζ hζ r (hL.trans_le hr.1))
      (spectralFreeNegativePhysical_hasDerivAt ell b ζ hζ r (hL.trans_le hr.1))
    exact hd.continuousAt.continuousWithinAt
  have hcore := radialMatchedWeak_physical_core ell z hz₁ hz hc R hLR w hw ζ B u hu he
    Y hY hrep.symm
  by_contra hroot
  have hd : matchingColumnDeterminant
      (spectralFreeCoreBoundary ell L (spectralFreePositivePhysical ell b ζ L))
      (spectralFreeCoreBoundary ell L (spectralFreeNegativePhysical ell b ζ L)) ≠ 0 := by
    rw [spectralFreeNegativePhysical_eq]
    exact fun h => hroot ((spectralFreeCoreBoundary_zero_iff_spectralSlowDeterminant ell b L ζ hL hζ).mp h)
  change spectralFreeCoreBoundary ell L
    (c.1 • spectralFreePositivePhysical ell b ζ L+c.2 • spectralFreeNegativePhysical ell b ζ L)=0 at hcore
  rw [spectralFreeCoreBoundary_linear] at hcore
  obtain ⟨hc1,hc2⟩ := matchingColumn_coefficients_zero _ _ c.1 c.2 hd hcore
  obtain ⟨hf,_,C,hC,_⟩ := radialMatchedWeak_core ell z hc R hLR w hw ζ B u hu he
  apply hne
  apply spectralHarmonicObservation_zero_of_exterior_gauge ell L R hL hLR u Q
    (fun r hr => radialShootingFreeExterior_ne_zero z r hr.1.le) hf C hC
  intro r hr
  rw [hrep hr]
  simp only [hc1,hc2,zero_smul,add_zero]

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedWeak_nonzero_slowDeterminant_of_boundary_oai := @OAI.DefocusingNLS.radialMatchedWeak_nonzero_slowDeterminant_of_boundary_oai
