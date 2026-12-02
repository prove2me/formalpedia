-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedWeak_observation_line
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:19.210863+00:00
-- url     : https://prove2.me/submissions/6d4b2d18-13d9-4cfa-8016-f336d31a66a3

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
import Theorems.hex_07.hex_6e.Thm_OAI_DefocusingNLS_radialMatchedWeak_free_coefficients

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_AnalyticMatchingColumn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The analytic boundary column and its normalized tail representation -/

open Matrix

namespace DefocusingNLS

theorem slowBoundaryColumn_ne_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowBoundaryColumn q m s ≠ 0 := by
  rw [slowBoundaryColumn_eq_jet q m s hq hsre hsim]
  intro hz
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h₀ h₁
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  exact (regularizedSlowSolution_jet_nonzero q m (-s) hq (by simp [hsre]) hs0).elim
    (fun h => h h₀) (fun h => h (neg_eq_zero.mp h₁))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional criterion excluding matching zeros

Positivity of the sum of forward cone forms excludes two dependent nonzero
matching columns with nonpositive individual forms.
-/

open Matrix

namespace DefocusingNLS

theorem matchingColumnDeterminant_eq_zero_imp_smul (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hdet : matchingColumnDeterminant u v = 0) :
    ∃ a : ℂ, v = a • u := by
  change u 0 * v 1 - u 1 * v 0 = 0 at hdet
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu
      ext i
      fin_cases i <;> simp [h₀, hz]
    have hv₀ : v 0 = 0 := by
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left h₁
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀, hv₀, h₁]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [h₀]
    · change v 1 = (v 0 / u 0) * u 1
      field_simp [h₀]
      linear_combination hdet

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeObservationLine
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exterior physical values and regular core continuation determine the
entire compact observation, including its boundary traces. -/

open Set
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_sub_smul (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u v : SpectralHarmonicEnergy ell R) (a : ℂ) (r : ℝ) :
    spectralHarmonicRepresentative ell R hR (u - a • v) r =
      spectralHarmonicRepresentative ell R hR u r -
        a * spectralHarmonicRepresentative ell R hR v r := by
  unfold spectralHarmonicRepresentative spectralRadialRepresentative
  split_ifs <;> simp only [map_sub, map_smul, smul_eq_mul, mul_zero, sub_self]

theorem spectralHarmonicObservation_zero_of_core_exterior (ell : ℕ) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (u : SpectralHarmonicPair ell R)
    (hf : ∀ r ∈ Ioc 0 L,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r = 0)
    (C : ℂ) (hg : ∀ r ∈ Ioc 0 L,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r = C * (r : ℂ)^ell)
    (he : ∀ r ∈ Ioo L R,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r = 0 ∧
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r = 0) :
    spectralHarmonicObservation ell R (hL.trans hLR) u = 0 := by
  let f := spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst
  let g := spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd
  have hcl : Icc L R ⊆ closure (Ioo L R) := by rw [closure_Ioo hLR.ne]
  have hF : EqOn f 0 (Icc L R) :=
    (show EqOn f 0 (Ioo L R) from fun r hr => (he r hr).1).of_subset_closure
      (spectralHarmonicRepresentative_continuousOn_closed ell R L (hL.trans hLR) hL u.fst)
      continuousOn_const Ioo_subset_Icc_self hcl
  have hG : EqOn g 0 (Icc L R) :=
    (show EqOn g 0 (Ioo L R) from fun r hr => (he r hr).2).of_subset_closure
      (spectralHarmonicRepresentative_continuousOn_closed ell R L (hL.trans hLR) hL u.snd)
      continuousOn_const Ioo_subset_Icc_self hcl
  have hC : C = 0 := by
    have hh : C * (L : ℂ)^ell = 0 := (hg L ⟨hL, le_rfl⟩).symm.trans (hG ⟨le_rfl, hLR.le⟩)
    exact (mul_eq_zero.mp hh).resolve_right
      (pow_ne_zero ell (Complex.ofReal_ne_zero.mpr hL.ne'))
  apply spectralHarmonicObservation_zero_of_representatives
  · intro r hr
    by_cases hrl : r ≤ L
    · exact hf r ⟨hr.1, hrl⟩
    · exact hF ⟨(lt_of_not_ge hrl).le, hr.2⟩
  · intro r hr
    by_cases hrl : r ≤ L
    · rw [hg r ⟨hr.1, hrl⟩, hC, zero_mul]
    · exact hG ⟨(lt_of_not_ge hrl).le, hr.2⟩

theorem spectralHarmonicObservation_eq_of_gauge_values (ell : ℕ) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (u v : SpectralHarmonicPair ell R)
    (Q : ℝ → ℂ) (hQ : ∀ r ∈ Ioo L R, Q r ≠ 0) (a C D : ℂ)
    (hfu : ∀ r ∈ Ioc 0 L, spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r = 0)
    (hfv : ∀ r ∈ Ioc 0 L, spectralHarmonicRepresentative ell R (hL.trans hLR) v.fst r = 0)
    (hgu : ∀ r ∈ Ioc 0 L, spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r = C*(r : ℂ)^ell)
    (hgv : ∀ r ∈ Ioc 0 L, spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd r = D*(r : ℂ)^ell)
    (he : ∀ r ∈ Ioo L R,
      (spectralPhysicalGaugePair Q
        (spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst)
        (spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd) r).1.1 =
        a * (spectralPhysicalGaugePair Q
          (spectralHarmonicRepresentative ell R (hL.trans hLR) v.fst)
          (spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd) r).1.1 ∧
      (spectralPhysicalGaugePair Q
        (spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst)
        (spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd) r).2.1 =
        a * (spectralPhysicalGaugePair Q
          (spectralHarmonicRepresentative ell R (hL.trans hLR) v.fst)
          (spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd) r).2.1) :
    spectralHarmonicObservation ell R (hL.trans hLR) u =
      a • spectralHarmonicObservation ell R (hL.trans hLR) v := by
  have hz : spectralHarmonicObservation ell R (hL.trans hLR) (u - a • v) = 0 := by
    refine spectralHarmonicObservation_zero_of_core_exterior ell L R hL hLR (u - a • v)
      ?_ (C - a * D) ?_ ?_
    · intro r hr
      change spectralHarmonicRepresentative ell R (hL.trans hLR) (u.fst - a • v.fst) r = 0
      rw [spectralHarmonicRepresentative_sub_smul, hfu r hr, hfv r hr]
      ring
    · intro r hr
      change spectralHarmonicRepresentative ell R (hL.trans hLR) (u.snd - a • v.snd) r = _
      rw [spectralHarmonicRepresentative_sub_smul, hgu r hr, hgv r hr]
      ring
    · intro r hr
      have hp := (he r hr).1
      have hm := (he r hr).2
      dsimp only [spectralPhysicalGaugePair] at hp hm
      have hplus :
          spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r +
            Complex.I * spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r =
          a * (spectralHarmonicRepresentative ell R (hL.trans hLR) v.fst r +
            Complex.I * spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd r) := by
        apply mul_left_cancel₀ (hQ r hr)
        calc
          _ = a * (Q r * _) := hp
          _ = _ := by ring
      have hminus :
          spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r -
            Complex.I * spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r =
          a * (spectralHarmonicRepresentative ell R (hL.trans hLR) v.fst r -
            Complex.I * spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd r) := by
        apply mul_left_cancel₀ (star_ne_zero.mpr (hQ r hr))
        calc
          _ = a * (star (Q r) * _) := hm
          _ = _ := by ring
      constructor
      · change spectralHarmonicRepresentative ell R (hL.trans hLR) (u.fst - a • v.fst) r = 0
        rw [spectralHarmonicRepresentative_sub_smul]
        linear_combination (hplus + hminus) / 2
      · change spectralHarmonicRepresentative ell R (hL.trans hLR) (u.snd - a • v.snd) r = 0
        rw [spectralHarmonicRepresentative_sub_smul]
        apply (mul_eq_zero.mp (show Complex.I *
          (spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r -
            a * spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd r) = 0 from ?_)).resolve_left Complex.I_ne_zero
        linear_combination (hplus - hminus) / 2
  rw [map_sub, map_smul, sub_eq_zero] at hz
  exact hz

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralKernelCoefficientLine
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free boundary conditions have at most one independent coefficient
vector. Nonvanishing is proved for the actual normalized H column. -/

namespace DefocusingNLS

theorem matchingColumn_kernel_line (u v : Fin 2 → ℂ) (hu : u ≠ 0)
    (hz : matchingColumnDeterminant u v = 0) (a b : ℂ × ℂ) (ha : a ≠ 0)
    (hA : a.1 • u + a.2 • v = 0) (hB : b.1 • u + b.2 • v = 0) :
    ∃ t : ℂ, b = t • a := by
  obtain ⟨k, hk⟩ := matchingColumnDeterminant_eq_zero_imp_smul u v hu hz
  have hcoeff (p : ℂ × ℂ) (hp : p.1 • u + p.2 • v = 0) : p.1 + p.2 * k = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_right hu
    rw [add_smul, mul_smul, ← hk]
    exact hp
  have hAc := hcoeff a hA
  have hBc := hcoeff b hB
  have ha2 : a.2 ≠ 0 := by
    intro h
    have ha1 : a.1 = 0 := by simpa only [h, zero_mul, add_zero] using hAc
    exact ha (Prod.ext ha1 h)
  let t : ℂ := b.2 / a.2
  have ht : t * a.2 = b.2 := div_mul_cancel₀ _ ha2
  refine ⟨t, Prod.ext ?_ ?_⟩
  · change b.1 = t * a.1
    have ha1 : a.1 = -a.2 * k := by linear_combination hAc
    have hb1 : b.1 = -b.2 * k := by linear_combination hBc
    rw [ha1, hb1, ← ht]
    ring
  · exact ht.symm

theorem spectralFreePositivePhysical_core_ne_zero (ell : ℕ) (b r : ℝ)
    (z : ℂ) (hr : 0 < r) (hz : -(1/32 : ℝ) ≤ z.re) :
    spectralFreeCoreBoundary ell r (spectralFreePositivePhysical ell b z r) ≠ 0 := by
  let q := spectralQ ell 1 b z
  let x := radialFreeSlowArgument (Real.log r)
  let a := Complex.exp (((ell : ℂ) - 2 * q) * (Real.log r : ℂ)) * x ^ q
  let u := slowBoundaryColumn q (ell + 6) (-x)
  have hq : -1 < q.re := by
    dsimp only [q]
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  obtain ⟨ha, he⟩ := spectralFreeAngularPhysical_eq_boundaryColumn ell q hq r
  change a ≠ 0 at ha
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero _
  have hxim : x.im ≠ 0 := by
    intro h
    exact hx (Complex.ext (radialFreeSlowArgument_re _) h)
  have hu : u ≠ 0 := slowBoundaryColumn_ne_zero q (ell + 6) (-x) hq
    (by simp only [Complex.neg_re, x, radialFreeSlowArgument_re, neg_zero])
    (by simpa only [Complex.neg_im, neg_ne_zero] using hxim)
  intro hzero
  have h0 := congrFun hzero 0
  have h1 := congrFun hzero 1
  simp only [spectralFreeCoreBoundary, spectralFreePositivePhysical,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, add_zero, sub_zero] at h0 h1
  change (spectralPhysicalJet ((ell : ℂ) - 2 * q) (spectralFreeSlowJet q (ell + 6)) r).1 = 0 at h0
  change (spectralPhysicalJet ((ell : ℂ) - 2 * q) (spectralFreeSlowJet q (ell + 6)) r).2 -
    (ell : ℂ) / (r : ℂ) *
      (spectralPhysicalJet ((ell : ℂ) - 2 * q) (spectralFreeSlowJet q (ell + 6)) r).1 = 0 at h1
  rw [he] at h0 h1
  change a * u 0 = 0 at h0
  change a / (r : ℂ) * ((ell : ℂ) * u 0 - 2 * x * u 1) -
    (ell : ℂ) / (r : ℂ) * (a * u 0) = 0 at h1
  have hu0 : u 0 = 0 := (mul_eq_zero.mp h0).resolve_left ha
  have hu1 : u 1 = 0 := by
    rw [hu0] at h1
    simp only [mul_zero, zero_sub, sub_zero, mul_neg, neg_eq_zero] at h1
    have hfac : a / (r : ℂ) * (2 * x) ≠ 0 :=
      mul_ne_zero (div_ne_zero ha (Complex.ofReal_ne_zero.mpr hr.ne'))
        (mul_ne_zero (by norm_num) hx)
    exact (mul_eq_zero.mp (by simpa only [mul_assoc] using h1)).resolve_left hfac
  apply hu
  funext j
  fin_cases j
  · exact hu0
  · exact hu1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedKernelLine
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual constrained limiting pencil has a one-dimensional kernel
whenever its kernel is nonzero. The proof uses its physical H coefficients
and unique harmonic continuation into the core. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialMatchedWeak_observation_line_oai (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1 = 0) (hz : diskProfile (profileMatchingParameter z) = 0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density = radialMatchedFreeMassFunction z)
    (ζ : ℂ) (hζ : -(1/32 : ℝ) ≤ ζ.re) (u v : SpectralHarmonicPair ell R)
    (hu : u ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hv : v ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hne : spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) u ≠ 0)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)) ≠ 0)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hBoundary : B = spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R)
      (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R)
        (spectralJetRobin
          (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)
          (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))))
    (heu : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ t : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u t =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u)) t)
    (hev : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ t : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w v t =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR v)) t) :
    ∃ a : ℂ, spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) v =
      a • spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) u := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let P := spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ
  let N := spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ
  obtain ⟨cu, hcu, hru⟩ := radialMatchedWeak_free_coefficients ell z hz₁ hz hc R hLR
    w hw ζ hζ u hu hdet B hBoundary heu
  obtain ⟨cv, hcv, hrv⟩ := radialMatchedWeak_free_coefficients ell z hz₁ hz hc R hLR
    w hw ζ hζ v hv hdet B hBoundary hev
  obtain ⟨hfu, _, Cu, hgu, _⟩ := radialMatchedWeak_core ell z hc R hLR w hw ζ B u hu heu
  obtain ⟨hfv, _, Cv, hgv, _⟩ := radialMatchedWeak_core ell z hc R hLR w hw ζ B v hv hev
  have hcune : cu ≠ 0 := by
    intro hzcu
    apply hne
    apply spectralHarmonicObservation_zero_of_exterior_gauge ell L R hL hLR u
      (radialShootingFreeExterior z) (fun r hr => radialShootingFreeExterior_ne_zero z r hr.1.le)
      hfu Cu hgu
    intro r hr
    rw [hru hr, hzcu]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]
  have hD : matchingColumnDeterminant (spectralFreeCoreBoundary ell L (P L))
      (spectralFreeCoreBoundary ell L (N L)) = 0 := by
    by_contra hD
    obtain ⟨h1,h2⟩ := matchingColumn_coefficients_zero _ _ cu.1 cu.2 hD hcu
    exact hcune (Prod.ext h1 h2)
  obtain ⟨a, ha⟩ := matchingColumn_kernel_line _ _
    (spectralFreePositivePhysical_core_ne_zero ell _ L ζ hL hζ) hD cu cv hcune hcu hcv
  refine ⟨a, ?_⟩
  apply spectralHarmonicObservation_eq_of_gauge_values ell L R hL hLR v u
    (radialShootingFreeExterior z) (fun r hr => radialShootingFreeExterior_ne_zero z r hr.1.le)
    a Cv Cu hfv hfu hgv hgu
  intro r hr
  have heq : spectralPhysicalGaugePair (radialShootingFreeExterior z)
      (spectralHarmonicRepresentative ell R (hL.trans hLR) v.fst)
      (spectralHarmonicRepresentative ell R (hL.trans hLR) v.snd) r =
      a • spectralPhysicalGaugePair (radialShootingFreeExterior z)
        (spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst)
        (spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd) r := by
    rw [hrv hr, hru hr, ha]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]
  exact ⟨congrArg (fun X : E₄ => X.1.1) heq, congrArg (fun X : E₄ => X.2.1) heq⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedWeak_observation_line_oai := @OAI.DefocusingNLS.radialMatchedWeak_observation_line_oai
