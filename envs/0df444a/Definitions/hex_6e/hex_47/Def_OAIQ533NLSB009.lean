-- Prove2me | Definitions.hex_6e.hex_47.Def_OAIQ533NLSB009
-- name    : OAIQ533NLSB009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:40:03.780526+00:00
-- url     : https://prove2.me/theorems/6e47f81f-52d1-5007-9d96-b926be0f2662
-- title:
--   Definitions bundle OAIQ533NLSB009 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 43 declarations of OpenAI's Lean: 15 definitions and 28 theorems. The definitions and types are `OAI.DefocusingNLS.SpectralPenaltyFamily.compactDerivativePencilNormed`, `OAI.DefocusingNLS.SpectralPenaltyFamily.derivativeCoefficientSpaceNormed`, `OAI.DefocusingNLS.SpectralPenaltyFamily.derivativePencilSpaceNormed`, `OAI.DefocusingNLS.SpectralPenaltyFamily.inverse`, `OAI.DefocusingNLS.SpectralPenaltyFamily.limitInverse`, `OAI.DefocusingNLS.SpectralPenaltyFamily.observedInverse`, `OAI.DefocusingNLS.SpectralPenaltyFamily.observedLimitInverse`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm`, `OAI.DefocusingNLS.SpectralPenaltyFamily.pencilSpaceNormed`, `OAI.DefocusingNLS.boundedCircularCoefficientAction`, `OAI.DefocusingNLS.classicalSourcePencilNormed`, `OAI.DefocusingNLS.spectralHarmonicCoreInverse`, `OAI.DefocusingNLS.spectralHarmonicCutoff`, `OAI.DefocusingNLS.spectralHarmonicMultiplier`, `OAI.DefocusingNLS.spectralHarmonicPenaltyInverse`.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Profile_RadialMatchedClassicalSourcePencil`, `DefocusingNLS_Spectrum_SpectralBoundedCoefficientAction`, `DefocusingNLS_Spectrum_SpectralCircularSource`, `DefocusingNLS_Spectrum_SpectralClassicalPairing`, `DefocusingNLS_Spectrum_SpectralCompactPencilDerivative`, `DefocusingNLS_Spectrum_SpectralCoreTestDensity`, `DefocusingNLS_Spectrum_SpectralCoreTestExtension`, `DefocusingNLS_Spectrum_SpectralCutoffDerivativeLimit`, `DefocusingNLS_Spectrum_SpectralHarmonicCoreInverse`, `DefocusingNLS_Spectrum_SpectralHarmonicCutoff`, `DefocusingNLS_Spectrum_SpectralHarmonicFormLimit`, `DefocusingNLS_Spectrum_SpectralHarmonicMultiplier`, `DefocusingNLS_Spectrum_SpectralHarmonicPenalty`, `DefocusingNLS_Spectrum_SpectralHarmonicPenaltyLimit`, `DefocusingNLS_Spectrum_SpectralHarmonicWeightDifference`, `DefocusingNLS_Spectrum_SpectralL2CutoffLimit`, `DefocusingNLS_Spectrum_SpectralPenaltyEquation`, `DefocusingNLS_Spectrum_SpectralPenaltyFamily`, `DefocusingNLS_Spectrum_SpectralPenaltyNormLimit`, `DefocusingNLS_Spectrum_SpectralPenaltyObservationLimit`, `DefocusingNLS_Spectrum_SpectralPenaltyWeakEquation`, `DefocusingNLS_Spectrum_SpectralPencilDerivative`, `DefocusingNLS_Spectrum_SpectralPencilLimit`, `DefocusingNLS_Spectrum_SpectralRadialCollarMultiplier`, `DefocusingNLS_Spectrum_SpectralWeightedCoreWeak`.
--
--   **Imports.** It imports the bundles `OAIQ533NLSB007` and `OAIQ533NLSB008` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ533NLSB011`; the statements `OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_second_classical`, `OAI.DefocusingNLS.radialMatchedSource_first_test` and `OAI.DefocusingNLS.radialMatchedSource_second_test`; the proofs of `OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_second_classical`, `OAI.DefocusingNLS.radialMatchedClassical_pencil`, `OAI.DefocusingNLS.radialMatchedPhysical_source_pencil`, `OAI.DefocusingNLS.radialMatchedSource_first_test` and `OAI.DefocusingNLS.radialMatchedSource_second_test`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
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
import Definitions.hex_53.hex_0d.Def_OAIQ533NLSB007
import Definitions.hex_79.hex_0b.Def_OAIQ533NLSB008

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPenalty
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-penalized inverse for the weighted harmonic pair form. -/

open MeasureTheory InnerProductSpace
namespace DefocusingNLS

noncomputable def spectralHarmonicPenaltyInverse (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (a : ℝ) (ha : 0 < a) :
    StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] SpectralHarmonicPair ell R :=
  spectralCoercivePenaltyInverse (spectralHarmonicPairForm ell R w) c hc
    (spectralHarmonicPairForm_lower ell R w c hcr hca) (spectralHarmonicFirstValue ell R)
    (spectralWeightedPressure R w p hpm hpb)
    (spectralWeightedPressure_nonneg R w (hcr.mono (fun _ hr => hc.le.trans hr)) p hpm hpb hpn) a ha

theorem spectralHarmonicPenaltyInverse_norm (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (a : ℝ) (ha : 0 < a)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) :
    ‖spectralHarmonicPenaltyInverse ell R w c hc hcr hca p hpm hpb hpn a ha F‖ ≤ ‖F‖/c :=
  spectralCoercivePenaltyInverse_norm _ _ _ _ _ _ _ _ _ _

theorem spectralHarmonicPenaltyInverse_energy (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (a : ℝ) (ha : 0 < a)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) :
    let u := spectralHarmonicFirstValue ell R
      (spectralHarmonicPenaltyInverse ell R w c hc hcr hca p hpm hpb hpn a ha F)
    (∫ r, w.density r*p r*‖u r‖^2 ∂radialPressureMeasure R) ≤ a*‖F‖^2/c := by
  intro u
  have he := spectralCoercivePenaltyInverse_energy (spectralHarmonicPairForm ell R w) c hc
    (spectralHarmonicPairForm_lower ell R w c hcr hca) (spectralHarmonicFirstValue ell R)
    (spectralWeightedPressure R w p hpm hpb)
    (spectralWeightedPressure_nonneg R w (hcr.mono (fun _ hr => hc.le.trans hr)) p hpm hpb hpn) a ha F
  change inner ℝ (spectralWeightedPressure R w p hpm hpb u) u ≤ _ at he
  rw [spectralWeightedPressure,spectralL2Multiplier_quadratic] at he
  exact he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPenaltyLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted penalty estimate enforces the same unweighted core constraint. -/

open MeasureTheory InnerProductSpace Filter Topology Set
namespace DefocusingNLS

theorem spectralHarmonicPenaltyInverse_unweightedEnergy (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (a : ℝ) (ha : 0 < a)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) :
    let u := spectralHarmonicFirstValue ell R
      (spectralHarmonicPenaltyInverse ell R w c hc hcr hca p hpm hpb hpn a ha F)
    0 ≤ (∫ r, p r*‖u r‖^2 ∂radialPressureMeasure R) ∧
      (∫ r, p r*‖u r‖^2 ∂radialPressureMeasure R) ≤ a*‖F‖^2/c^2 := by
  intro u
  have hdom := spectralWeightedPressure_dominates R w c hcr p hpm hpb hpn u
  rw [spectralPressureOperator_quadratic,spectralWeightedPressure,spectralL2Multiplier_quadratic] at hdom
  have he := spectralHarmonicPenaltyInverse_energy ell R w c hc hcr hca p hpm hpb hpn a ha F
  change (∫ r, w.density r*p r*‖u r‖^2 ∂radialPressureMeasure R) ≤ _ at he
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hpn] with r hr
    exact mul_nonneg hr (sq_nonneg _)
  · apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    have hm := mul_le_mul_of_nonneg_left (hdom.trans he) hc.le
    have heq : c*(a*‖F‖^2/c)=a*‖F‖^2 := by field_simp
    rw [heq] at hm
    nlinarith

theorem spectralHarmonicPenaltyInverse_core_limit (ell : ℕ) (R l b : ℝ) (hb : 0 < b)
    (w : ℕ → SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, c ≤ (w n).density r)
    (hca : ∀ n, ∀ᵐ r ∂spectralAngularMeasure R, c ≤ (w n).density r)
    (p : ℕ → ℝ → ℝ) (hpm : ∀ n, AEStronglyMeasurable (p n) (radialPressureMeasure R))
    (hpb : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖p n r‖ ≤ 1)
    (hpn : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p n r)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (F : ℕ → StrongDual ℝ (SpectralHarmonicPair ell R)) (M : ℝ) (hF : ∀ n, ‖F n‖ ≤ M)
    (hweak : ∀ φ : ℝ → ℝ, Integrable φ (radialPressureMeasure R) →
      Tendsto (fun n => ∫ r, p n r*φ r ∂radialPressureMeasure R) atTop
        (𝓝 (∫ r, (Iic l).indicator (fun _ : ℝ => b) r*φ r ∂radialPressureMeasure R)))
    (v : SpectralHarmonicPair ell R)
    (hvol : Tendsto (fun n => spectralHarmonicFirstValue ell R
      (spectralHarmonicPenaltyInverse ell R (w n) c hc (hcr n) (hca n)
        (p n) (hpm n) (hpb n) (hpn n) (a n) (ha n) (F n))) atTop
          (𝓝 (spectralHarmonicFirstValue ell R v))) :
    v ∈ spectralHarmonicCoreSubspace ell R l := by
  apply (spectralHarmonicCore_mem ell R l v).2
  apply spectral_pressure_core_constraint R l b hb p hpm hpb hweak _ _ hvol a ha0 (M^2/c^2)
  intro n
  have he := spectralHarmonicPenaltyInverse_unweightedEnergy ell R (w n) c hc (hcr n) (hca n)
    (p n) (hpm n) (hpb n) (hpn n) (a n) (ha n) (F n)
  refine ⟨he.1,he.2.trans ?_⟩
  have hM : 0 ≤ M := (norm_nonneg (F n)).trans (hF n)
  have hsq := (sq_le_sq₀ (norm_nonneg (F n)) hM).2 (hF n)
  calc
    a n*‖F n‖^2/c^2 ≤ a n*M^2/c^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (ha n).le) (sq_nonneg c)
    _ = M^2/c^2*a n := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact variational equation of the weighted pressure-penalized inverse. -/

open MeasureTheory InnerProductSpace
namespace DefocusingNLS

theorem spectralHarmonicPenaltyInverse_equation (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (a : ℝ) (ha : 0 < a)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (v : SpectralHarmonicPair ell R) :
    let u := spectralHarmonicPenaltyInverse ell R w c hc hcr hca p hpm hpb hpn a ha F
    spectralHarmonicPairForm ell R w u v+
      a⁻¹*inner ℝ (spectralWeightedPressure R w p hpm hpb (spectralHarmonicFirstValue ell R u))
        (spectralHarmonicFirstValue ell R v)=F v := by
  exact spectralCoerciveInverse_equation
    (spectralCoercivePenaltyForm (spectralHarmonicPairForm ell R w)
      (spectralHarmonicFirstValue ell R) (spectralWeightedPressure R w p hpm hpb) a)
    (spectralCoercivePenaltyForm_coercive (spectralHarmonicPairForm ell R w) c hc
      (spectralHarmonicPairForm_lower ell R w c hcr hca) (spectralHarmonicFirstValue ell R)
      (spectralWeightedPressure R w p hpm hpb)
      (spectralWeightedPressure_nonneg R w (hcr.mono (fun _ hr => hc.le.trans hr)) p hpm hpb hpn)
      a ha) F v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCollarMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative of a collar cutoff is controlled by the local derivative energy. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem spectralRadialCollarMultiplier_bound (R l U : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlU : l ≤ U) (hUR : U ≤ R) (d : ℝ → ℝ)
    (hd : AEStronglyMeasurable d (radialPressureMeasure R)) (M : ℝ)
    (hM : ∀ᵐ r ∂radialPressureMeasure R, ‖d r‖ ≤ M)
    (hs : ∀ r ∉ Icc l U, d r=0) (u : SpectralRadialEnergy R)
    (hu : spectralRadialPointValue R hR l hl u=0) :
    ‖spectralL2ComplexMultiplier (radialPressureMeasure R) d hd M hM (spectralRadialValue R u)‖^2 ≤
      M^2*(U-l)^2*R^11*(l^11)⁻¹*
        ‖spectralRadialIntervalMask R l U (spectralRadialDerivative R u)‖^2 := by
  let v := spectralL2ComplexMultiplier (radialPressureMeasure R) d hd M hM (spectralRadialValue R u)
  let E := ‖spectralRadialIntervalMask R l U (spectralRadialDerivative R u)‖^2
  let B := M^2*(U-l)*(l^11)⁻¹*E
  have hB : 0 ≤ B := by dsimp [B,E] <;> positivity
  have hlocal (r : ℝ) (hr : r ∈ Icc l U) :
      ‖spectralRadialPointValue R hR r (hl.trans_le hr.1) u‖^2 ≤ (U-l)*(l^11)⁻¹*E := by
    have hi := spectralRadialPointValue_local_increment R l r U hR hl hr.1 hr.2 hUR u
    rw [hu,sub_zero] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 l) (inv_nonneg.mpr (pow_nonneg hl.le 11)))
      (sq_nonneg _))
  have hp : ∀ᵐ r ∂radialPressureMeasure R,
      ‖v r‖^2 ≤ (Icc l U).indicator (fun _ => B) r := by
    filter_upwards [spectralL2ComplexMultiplier_ae (radialPressureMeasure R) d hd M hM
        (spectralRadialValue R u),spectralRadialRepresentative_ae R hR u,hM]
        with r hv hr hdM
    rw [show v r=d r • spectralRadialValue R u r from hv]
    by_cases hm : r ∈ Icc l U
    · rw [indicator_of_mem hm,← hr,spectralRadialRepresentative,dite_eq_left (hl.trans_le hm.1),
        norm_smul,mul_pow]
      calc
        _ ≤ M^2*((U-l)*(l^11)⁻¹*E) := mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hdM 2) (hlocal r hm) (sq_nonneg _) (sq_nonneg _)
        _ = B := by dsimp [B] <;> ring
    · simp only [hs r hm,zero_smul,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
        indicator_of_notMem hm,le_refl]
  have hvint : Integrable (fun r => ‖v r‖^2) (radialPressureMeasure R) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hbi : Integrable ((Icc l U).indicator (fun _ : ℝ => B)) (radialPressureMeasure R) :=
    (integrable_const B).indicator measurableSet_Icc
  have hn : ‖v‖^2=∫ r, ‖v r‖^2 ∂radialPressureMeasure R := by
    rw [← real_inner_self_eq_norm_sq]
    change (∫ r, inner ℝ (v r) (v r) ∂radialPressureMeasure R)=_
    simp only [real_inner_self_eq_norm_sq]
  calc
    ‖v‖^2 = _ := hn
    _ ≤ ∫ r, (Icc l U).indicator (fun _ : ℝ => B) r ∂radialPressureMeasure R :=
      integral_mono_ae hvint hbi hp
    _ = B*(∫ _ in Icc l U, (1 : ℝ) ∂radialPressureMeasure R) := by
      rw [integral_indicator measurableSet_Icc,← integral_const_mul]
      simp only [mul_one]
    _ ≤ B*((U-l)*R^11) := mul_le_mul_of_nonneg_left
      (spectralRadialMeasure_collar_bound R l U hl.le hlU hUR) hB
    _ = _ := by dsimp [B,E] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCutoffDerivativeLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative-error coordinate of a shrinking smooth cutoff tends to zero. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialCutoffError_bound (R l ε : ℝ) (hR : 0 < R) (hl : 0 < l)
    (hε : 0 < ε) (hU : l+2*ε ≤ R) (u : SpectralRadialEnergy R)
    (hu : spectralRadialPointValue R hR l hl u=0) :
    ‖spectralRadialCutoffError R l ε hε u‖^2 ≤
      (4*spectralTransitionBound^2*R^11*(l^11)⁻¹)*
        ‖spectralRadialIntervalMask R l (l+2*ε) (spectralRadialDerivative R u)‖^2 := by
  let d := spectralCollarDerivativeWeight R l ε hε
  have h := spectralRadialCollarMultiplier_bound R l (l+2*ε) hR hl (by linarith) hU
    d.density d.radial_measurable d.bound d.radial_bound
    (spectralCollarCutoffDerivative_zero l ε · hε) u hu
  have heq : (spectralTransitionBound/ε)^2*(l+2*ε-l)^2=4*spectralTransitionBound^2 := by
    have he : l+2*ε-l=2*ε := by ring
    rw [he,← mul_pow]
    have hr : spectralTransitionBound/ε*(2*ε)=2*spectralTransitionBound := by
      field_simp [hε.ne']
    rw [hr]
    ring
  change _ ≤ (spectralTransitionBound/ε)^2*(l+2*ε-l)^2*R^11*(l^11)⁻¹*_ at h
  rw [heq] at h
  exact h

theorem spectralRadialCutoffError_tendsto_zero (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (hU : ∀ n, l+2*ε n ≤ R)
    (hε : Tendsto ε atTop (𝓝 0)) (u : SpectralRadialEnergy R)
    (hu : spectralRadialPointValue R hR l hl u=0) :
    Tendsto (fun n => spectralRadialCutoffError R l (ε n) (he n) u) atTop (𝓝 0) := by
  have hUp : Tendsto (fun n => l+2*ε n) atTop (𝓝 l) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hε)
  have hE := spectralRadialIntervalMask_tendsto_zero R l _ hUp (spectralRadialDerivative R u)
  have hs : Tendsto (fun n => ‖spectralRadialCutoffError R l (ε n) (he n) u‖^2)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _)
      (fun n => spectralRadialCutoffError_bound R l (ε n) hR hl (he n) (hU n) u hu)
    simpa using (tendsto_const_nhds.mul (hE.norm.pow 2))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth bounded cutoff multiplication preserves the completed harmonic H¹ domain. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicJetMultiplier_smooth (ell : ℕ) (R : ℝ)
    (w d : SpectralHarmonicWeight R) (hw : w.density.HasTemperateGrowth)
    (hd : ∀ r, HasDerivAt w.density (d.density r) r) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicJetMultiplier R w d (spectralSmoothHarmonicJet ell R f)=
      spectralSmoothHarmonicJet ell R (spectralSmoothCutoff w.density f) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)).injective
  apply Prod.ext
  · apply (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialL2 R) (SpectralRadialL2 R)).injective
    apply Prod.ext
    · change spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
        w.radial_measurable w.bound w.radial_bound (spectralRadialSmoothValue R f)=
        spectralRadialSmoothValue R (spectralSmoothCutoff w.density f)
      exact spectralSmoothCutoff_L2 _ _ hw _ _ _ f
    · change spectralL2ComplexMultiplier (radialPressureMeasure R) d.density
        d.radial_measurable d.bound d.radial_bound (spectralRadialSmoothValue R f)+
        spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
          w.radial_measurable w.bound w.radial_bound
            (spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f))=
        spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ (spectralSmoothCutoff w.density f))
      apply Lp.ext
      filter_upwards [Lp.coeFn_add
          (spectralL2ComplexMultiplier (radialPressureMeasure R) d.density d.radial_measurable
            d.bound d.radial_bound (spectralRadialSmoothValue R f))
          (spectralL2ComplexMultiplier (radialPressureMeasure R) w.density w.radial_measurable
            w.bound w.radial_bound (spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f))),
        spectralL2ComplexMultiplier_ae (radialPressureMeasure R) d.density
          d.radial_measurable d.bound d.radial_bound (spectralRadialSmoothValue R f),
        spectralL2ComplexMultiplier_ae (radialPressureMeasure R) w.density
          w.radial_measurable w.bound w.radial_bound
            (spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f)),
        spectralRadialSmoothValue_ae R f,spectralRadialSmoothValue_ae R (SchwartzMap.derivCLM ℂ ℂ f),
        spectralRadialSmoothValue_ae R (SchwartzMap.derivCLM ℂ ℂ (spectralSmoothCutoff w.density f))]
          with r hadd hdv hwv hf hdf hcut
      rw [hadd,Pi.add_apply,hdv,hwv,hf,hdf,hcut]
      simpa only [Complex.real_smul] using (spectralSmoothCutoff_derivative w.density d.density hw hd f r).symm
  · change spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
      w.angular_measurable w.bound w.angular_bound
        ((Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ) • spectralSmoothAngularValue R f)=
      (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ) •
        spectralSmoothAngularValue R (spectralSmoothCutoff w.density f)
    rw [map_smul]
    congr 1
    exact spectralSmoothCutoff_L2 _ _ hw _ _ _ f

theorem spectralHarmonicJetMultiplier_mem (ell : ℕ) (R : ℝ)
    (w d : SpectralHarmonicWeight R) (hw : w.density.HasTemperateGrowth)
    (hd : ∀ r, HasDerivAt w.density (d.density r) r) (u : SpectralHarmonicEnergy ell R) :
    spectralHarmonicJetMultiplier R w d u ∈ spectralHarmonicSubspace ell R := by
  let K := spectralHarmonicJetMultiplier R w d
  let S := spectralHarmonicSubspace ell R
  have hr : LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap ≤
      S.comap K.toLinearMap := by
    rintro _ ⟨f,rfl⟩
    change spectralHarmonicJetMultiplier R w d (spectralSmoothHarmonicJet ell R f) ∈ S
    rw [spectralHarmonicJetMultiplier_smooth ell R w d hw hd f]
    exact (LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap).le_topologicalClosure
      ⟨spectralSmoothCutoff w.density f,rfl⟩
  have hc : IsClosed ((S.comap K.toLinearMap : Submodule ℂ (SpectralHarmonicJet R)) :
      Set (SpectralHarmonicJet R)) :=
    (LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap).isClosed_topologicalClosure.preimage K.continuous
  exact (LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap).topologicalClosure_minimal hr hc u.property

noncomputable def spectralHarmonicMultiplier (ell : ℕ) (R : ℝ)
    (w d : SpectralHarmonicWeight R) (hw : w.density.HasTemperateGrowth)
    (hd : ∀ r, HasDerivAt w.density (d.density r) r) :
    SpectralHarmonicEnergy ell R →L[ℂ] SpectralHarmonicEnergy ell R :=
  ((spectralHarmonicJetMultiplier R w d).comp (spectralHarmonicSubspace ell R).subtypeL).codRestrict
    (spectralHarmonicSubspace ell R) (spectralHarmonicJetMultiplier_mem ell R w d hw hd)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2CutoffLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Strong L² cutoff convergence away from a core where the input vanishes. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralL2_cutoff_tendsto (μ : Measure ℝ) (l : ℝ) (q : ℕ → ℝ → ℝ)
    (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hb : ∀ n, ∀ᵐ r ∂μ, ‖q n r‖ ≤ 1)
    (hp : ∀ r, l < r → Tendsto (fun n => q n r) atTop (𝓝 1))
    (u : Lp ℂ 2 μ) (hu : (fun r => u r) =ᵐ[μ.restrict (Iic l)] 0) :
    Tendsto (fun n => spectralL2ComplexMultiplier μ (q n) (hq n) 1 (hb n) u)
      atTop (𝓝 u) := by
  let v := fun n => spectralL2ComplexMultiplier μ (q n) (hq n) 1 (hb n) u
  have hg : Integrable (fun r => 4*‖u r‖^2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul 4
  apply spectralL2_dominated_tendsto μ v u (fun r => 4*‖u r‖^2) hg
  · intro n
    filter_upwards [spectralL2ComplexMultiplier_ae μ (q n) (hq n) 1 (hb n) u,hb n]
      with r hr hbr
    have hn : ‖v n r-u r‖ ≤ 2*‖u r‖ := by
      calc
        _ ≤ ‖v n r‖+‖u r‖ := norm_sub_le _ _
        _ = ‖q n r‖*‖u r‖+‖u r‖ := by rw [show v n r=q n r • u r from hr,norm_smul]
        _ ≤ 1*‖u r‖+‖u r‖ := add_le_add (mul_le_mul_of_nonneg_right hbr (norm_nonneg (u r))) le_rfl
        _ = _ := by ring
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith
  · have hc : ∀ᵐ r ∂μ, r ≤ l → u r=0 := by
      simpa only [mem_Iic,Pi.zero_apply] using (ae_restrict_iff' measurableSet_Iic).mp hu
    have hm : ∀ᵐ r ∂μ, ∀ n, v n r=q n r • u r :=
      ae_all_iff.mpr (fun n => spectralL2ComplexMultiplier_ae μ (q n) (hq n) 1 (hb n) u)
    filter_upwards [hc,hm] with r hc hm
    by_cases hr : r ≤ l
    · simpa only [hm,hc hr,smul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · have ht := (hp r (lt_of_not_ge hr)).smul_const (u r)
      simpa only [hm,one_smul] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Strong convergence of collar cutoffs in the full harmonic H¹ norm. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

noncomputable def spectralHarmonicCutoff (ell : ℕ) (R l ε : ℝ) (hε : 0 < ε) :
    SpectralHarmonicEnergy ell R →L[ℂ] SpectralHarmonicEnergy ell R :=
  spectralHarmonicMultiplier ell R (spectralCollarWeight R l ε)
    (spectralCollarDerivativeWeight R l ε hε) (spectralCollarCutoff_temperate l ε)
    (spectralCollarCutoff_hasDerivAt l ε)

theorem spectralHarmonicCutoff_value (ell : ℕ) (R l ε : ℝ) (hε : 0 < ε)
    (u : SpectralHarmonicEnergy ell R) :
    spectralHarmonicValue ell R (spectralHarmonicCutoff ell R l ε hε u)=
      spectralL2ComplexMultiplier (radialPressureMeasure R) (spectralCollarWeight R l ε).density
        (spectralCollarWeight R l ε).radial_measurable (spectralCollarWeight R l ε).bound
        (spectralCollarWeight R l ε).radial_bound (spectralHarmonicValue ell R u) := rfl

theorem spectralHarmonicCutoff_derivative (ell : ℕ) (R l ε : ℝ) (hε : 0 < ε)
    (u : SpectralHarmonicEnergy ell R) :
    spectralHarmonicDerivative ell R (spectralHarmonicCutoff ell R l ε hε u)=
      spectralRadialCutoffError R l ε hε (spectralHarmonicRadialForget ell R u)+
      spectralL2ComplexMultiplier (radialPressureMeasure R) (spectralCollarWeight R l ε).density
        (spectralCollarWeight R l ε).radial_measurable (spectralCollarWeight R l ε).bound
        (spectralCollarWeight R l ε).radial_bound (spectralHarmonicDerivative ell R u) := rfl

theorem spectralHarmonicCutoff_tendsto (ell : ℕ) (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (hU : ∀ n, l+2*ε n ≤ R)
    (hε : Tendsto ε atTop (𝓝 0)) (u : SpectralHarmonicEnergy ell R)
    (hu : (fun r => spectralHarmonicValue ell R u r) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0) :
    Tendsto (fun n => spectralHarmonicCutoff ell R l (ε n) (he n) u) atTop (𝓝 u) := by
  let v := fun n => spectralHarmonicCutoff ell R l (ε n) (he n) u
  let w := fun n => spectralCollarWeight R l (ε n)
  have hlR : l ≤ R := by linarith [hU 0,he 0]
  have hp : ∀ r, l < r → Tendsto (fun n => (w n).density r) atTop (𝓝 1) :=
    fun r hr => spectralCollarCutoff_tendsto_one l r hr ε he hε
  have hv : Tendsto (fun n => spectralHarmonicValue ell R (v n)) atTop
      (𝓝 (spectralHarmonicValue ell R u)) := by
    exact spectralL2_cutoff_tendsto (radialPressureMeasure R) l (fun n => (w n).density)
      (fun n => (w n).radial_measurable) (fun n => (w n).radial_bound) hp _ hu
  have hcoreD := spectralRadialCore_derivative_zero R l hR hlR
    (spectralHarmonicRadialForget ell R u) hu
  have hdq := spectralL2_cutoff_tendsto (radialPressureMeasure R) l (fun n => (w n).density)
    (fun n => (w n).radial_measurable) (fun n => (w n).radial_bound) hp
    (spectralHarmonicDerivative ell R u) hcoreD
  have herror := spectralRadialCutoffError_tendsto_zero R l hR hl ε he hU hε
    (spectralHarmonicRadialForget ell R u)
    (spectralRadialCore_point_zero R l hR hl hlR _ hu)
  have hd : Tendsto (fun n => spectralHarmonicDerivative ell R (v n)) atTop
      (𝓝 (spectralHarmonicDerivative ell R u)) := by
    simpa only [v,w,spectralHarmonicCutoff_derivative,spectralCollarWeight,
      spectralContinuousWeight,zero_add] using herror.add hdq
  have hg : Tendsto (fun n => spectralHarmonicAngularValue ell R (v n)) atTop
      (𝓝 (spectralHarmonicAngularValue ell R u)) := by
    exact spectralL2_cutoff_tendsto (spectralAngularMeasure R) l (fun n => (w n).density)
      (fun n => (w n).angular_measurable) (fun n => (w n).angular_bound) hp _
      (spectralHarmonicCore_angular_zero ell R l u hu)
  have hvs := (tendsto_iff_norm_sub_tendsto_zero.mp hv).pow 2
  have hds := (tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2
  have hgs := (tendsto_iff_norm_sub_tendsto_zero.mp hg).pow 2
  have hs : Tendsto (fun n => ‖v n-u‖^2) atTop (𝓝 0) := by
    have h := (hvs.add hds).add hgs
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at h
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext n
    rw [spectralHarmonicEnergy_norm_sq,spectralRadialEnergy_norm_sq]
    change ‖spectralHarmonicValue ell R (v n-u)‖^2+
      ‖spectralHarmonicDerivative ell R (v n-u)‖^2+
      ‖spectralHarmonicAngularValue ell R (v n-u)‖^2=_
    simp only [map_sub]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoreTestDensity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Tests separated from the pressure core are dense in its constrained harmonic domain. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralHarmonicCutoff_core_zero (ell : ℕ) (R l ε : ℝ) (hε : 0 < ε)
    (u : SpectralHarmonicEnergy ell R) :
    (fun r => spectralHarmonicValue ell R (spectralHarmonicCutoff ell R l ε hε u) r)
      =ᵐ[(radialPressureMeasure R).restrict (Iic (l+ε))] 0 := by
  change ∀ᵐ r ∂(radialPressureMeasure R).restrict (Iic (l+ε)),
    spectralHarmonicValue ell R (spectralHarmonicCutoff ell R l ε hε u) r=0
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [spectralL2ComplexMultiplier_ae (radialPressureMeasure R)
    (spectralCollarWeight R l ε).density (spectralCollarWeight R l ε).radial_measurable
    (spectralCollarWeight R l ε).bound (spectralCollarWeight R l ε).radial_bound
    (spectralHarmonicValue ell R u)] with r hr hrl
  rw [spectralHarmonicCutoff_value,hr]
  change spectralCollarCutoff l ε r • spectralHarmonicValue ell R u r=0
  rw [spectralCollarCutoff_zero l ε r hε hrl,zero_smul]

theorem spectralHarmonicCore_test_dense (ell : ℕ) (R l : ℝ) (hl : 0 < l) (hlR : l < R)
    (u : SpectralHarmonicPair ell R) (hu : u ∈ spectralHarmonicCoreSubspace ell R l) :
    ∃ v : ℕ → SpectralHarmonicPair ell R,
      Tendsto v atTop (𝓝 u) ∧
      ∀ n, ∃ δ : ℝ, 0 < δ ∧ v n ∈ spectralHarmonicCoreSubspace ell R (l+δ) := by
  let ε := fun n : ℕ => ((R-l)/4)*(1/((n : ℝ)+1))
  have he (n : ℕ) : 0 < ε n := by dsimp [ε] <;> positivity
  have hU (n : ℕ) : l+2*ε n ≤ R := by
    have hN : 0 < (n : ℝ)+1 := by positivity
    have hq : 1/((n : ℝ)+1) ≤ 1 := (div_le_one hN).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ (R-l)/4 by positivity)
    dsimp [ε]
    nlinarith
  have ht : Tendsto ε atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((R-l)/4)*(1/((n : ℝ)+1))) atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_const_nhds (x := (R-l)/4)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have huc : (fun r => spectralHarmonicValue ell R u.fst r)
      =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0 :=
    (spectralHarmonicCore_mem ell R l u).mp hu
  have hc := spectralHarmonicCutoff_tendsto ell R l (hl.trans hlR) hl ε he hU ht u.fst huc
  let J := WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralHarmonicEnergy ell R)
    (SpectralHarmonicEnergy ell R)
  let v := fun n => J.symm (spectralHarmonicCutoff ell R l (ε n) (he n) u.fst,u.snd)
  refine ⟨v,?_,fun n => ⟨ε n,he n,?_⟩⟩
  · have hv := J.symm.continuous.continuousAt.tendsto.comp
      (hc.prodMk_nhds (tendsto_const_nhds (x := u.snd)))
    have hJu : J.symm (u.fst,u.snd)=u := rfl
    rw [hJu] at hv
    exact hv
  · apply (spectralHarmonicCore_mem ell R (l+ε n) (v n)).mpr
    exact spectralHarmonicCutoff_core_zero ell R l (ε n) (he n) u.fst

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

noncomputable def spectralHarmonicCoreInverse (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r) :
    StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] SpectralHarmonicPair ell R :=
  spectralRestrictedInverse (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca)

theorem spectralHarmonicCoreInverse_unique (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) (u : SpectralHarmonicPair ell R)
    (hu : u ∈ spectralHarmonicCoreSubspace ell R l)
    (he : ∀ v : SpectralHarmonicCore ell R l, spectralHarmonicPairForm ell R w u v=F v) :
    u=spectralHarmonicCoreInverse ell R l w c hc hcr hca F := by
  exact spectralRestrictedInverse_unique (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca) F u hu he

theorem spectralHarmonicCoreInverse_norm (ell : ℕ) (R l : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) :
    ‖spectralHarmonicCoreInverse ell R l w c hc hcr hca F‖ ≤ ‖F‖/c := by
  exact spectralRestrictedInverse_norm (spectralHarmonicCoreSubspace ell R l)
    (spectralHarmonicPairForm ell R w) c hc (spectralHarmonicPairForm_lower ell R w c hcr hca) F

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoreTestExtension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted core inverse is determined by tests supported away from the core. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralHarmonicCore_equation_of_separated (ell : ℕ) (R l : ℝ)
    (hl : 0 < l) (hlR : l < R) (w : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (F : StrongDual ℝ (SpectralHarmonicPair ell R))
    (he : ∀ (δ : ℝ), 0 < δ → ∀ v ∈ spectralHarmonicCoreSubspace ell R (l+δ),
      spectralHarmonicPairForm ell R w u v=F v) :
    ∀ v ∈ spectralHarmonicCoreSubspace ell R l, spectralHarmonicPairForm ell R w u v=F v := by
  intro v hv
  obtain ⟨vₙ,hlim,hvₙ⟩ := spectralHarmonicCore_test_dense ell R l hl hlR v hv
  have hn (n : ℕ) : spectralHarmonicPairForm ell R w u (vₙ n)=F (vₙ n) := by
    obtain ⟨δ,hδ,hmem⟩ := hvₙ n
    exact he δ hδ (vₙ n) hmem
  have hB := (spectralHarmonicPairForm ell R w u).continuous.continuousAt.tendsto.comp hlim
  have hF := F.continuous.continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique hB (hF.congr (fun n => (hn n).symm))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicWeightDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform mass-weight convergence controls the complete harmonic base form. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicForm_difference_bound (ell : ℕ) (R : ℝ)
    (w z : SpectralHarmonicWeight R) (δ : ℝ) (hδ : 0 ≤ δ)
    (hr : ∀ᵐ r ∂radialPressureMeasure R, ‖w.density r-z.density r‖ ≤ δ)
    (ha : ∀ᵐ r ∂spectralAngularMeasure R, ‖w.density r-z.density r‖ ≤ δ)
    (u v : SpectralHarmonicEnergy ell R) :
    ‖spectralHarmonicForm ell R w u v-spectralHarmonicForm ell R z u v‖ ≤ 3*δ*‖u‖*‖v‖ := by
  let P := fun q : SpectralHarmonicWeight R => spectralL2Multiplier (radialPressureMeasure R)
    q.density q.radial_measurable q.bound q.radial_bound
  let A := fun q : SpectralHarmonicWeight R => spectralL2Multiplier (spectralAngularMeasure R)
    q.density q.angular_measurable q.bound q.angular_bound
  let V := spectralHarmonicValue ell R
  let D := spectralHarmonicDerivative ell R
  let G := spectralHarmonicAngularValue ell R
  have hV := spectralL2Weight_inner_difference (radialPressureMeasure R) w.density z.density
    w.radial_measurable z.radial_measurable w.bound z.bound w.radial_bound z.radial_bound δ hr (V u) (V v)
  have hD := spectralL2Weight_inner_difference (radialPressureMeasure R) w.density z.density
    w.radial_measurable z.radial_measurable w.bound z.bound w.radial_bound z.radial_bound δ hr (D u) (D v)
  have hG := spectralL2Weight_inner_difference (spectralAngularMeasure R) w.density z.density
    w.angular_measurable z.angular_measurable w.bound z.bound w.angular_bound z.angular_bound δ ha (G u) (G v)
  have hnu := spectralHarmonicCoordinate_norms ell R u
  have hnv := spectralHarmonicCoordinate_norms ell R v
  have hbV : δ*‖V u‖*‖V v‖ ≤ δ*‖u‖*‖v‖ := by gcongr; exact hnu.1; exact hnv.1
  have hbD : δ*‖D u‖*‖D v‖ ≤ δ*‖u‖*‖v‖ := by gcongr; exact hnu.2.1; exact hnv.2.1
  have hbG : δ*‖G u‖*‖G v‖ ≤ δ*‖u‖*‖v‖ := by gcongr; exact hnu.2.2; exact hnv.2.2
  change ‖(inner ℝ (P w (V u)) (V v)+inner ℝ (P w (D u)) (D v)+inner ℝ (A w (G u)) (G v))-
    (inner ℝ (P z (V u)) (V v)+inner ℝ (P z (D u)) (D v)+inner ℝ (A z (G u)) (G v))‖ ≤ _
  have he : (inner ℝ (P w (V u)) (V v)+inner ℝ (P w (D u)) (D v)+inner ℝ (A w (G u)) (G v))-
      (inner ℝ (P z (V u)) (V v)+inner ℝ (P z (D u)) (D v)+inner ℝ (A z (G u)) (G v))=
      (inner ℝ (P w (V u)) (V v)-inner ℝ (P z (V u)) (V v))+
      (inner ℝ (P w (D u)) (D v)-inner ℝ (P z (D u)) (D v))+
      (inner ℝ (A w (G u)) (G v)-inner ℝ (A z (G u)) (G v)) := by ring
  rw [he]
  exact norm_add₃_le.trans (by linarith [hV.trans hbV,hD.trans hbD,hG.trans hbG])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicFormLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Passing to the limit in the base form with weak arguments and varying mass weights. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralHarmonicPairForm_difference_bound (ell : ℕ) (R : ℝ)
    (w z : SpectralHarmonicWeight R) (δ : ℝ) (hδ : 0 ≤ δ)
    (hr : ∀ᵐ r ∂radialPressureMeasure R, ‖w.density r-z.density r‖ ≤ δ)
    (ha : ∀ᵐ r ∂spectralAngularMeasure R, ‖w.density r-z.density r‖ ≤ δ)
    (u v : SpectralHarmonicPair ell R) :
    ‖spectralHarmonicPairForm ell R w u v-spectralHarmonicPairForm ell R z u v‖ ≤ 6*δ*‖u‖*‖v‖ := by
  have hf := spectralHarmonicForm_difference_bound ell R w z δ hδ hr ha u.fst v.fst
  have hs := spectralHarmonicForm_difference_bound ell R w z δ hδ hr ha u.snd v.snd
  have hfb : 3*δ*‖u.fst‖*‖v.fst‖ ≤ 3*δ*‖u‖*‖v‖ := by
    gcongr
    · exact WithLp.norm_fst_le _ u
    · exact WithLp.norm_fst_le _ v
  have hsb : 3*δ*‖u.snd‖*‖v.snd‖ ≤ 3*δ*‖u‖*‖v‖ := by
    gcongr
    · exact WithLp.norm_snd_le _ u
    · exact WithLp.norm_snd_le _ v
  change ‖(spectralHarmonicForm ell R w u.fst v.fst+spectralHarmonicForm ell R w u.snd v.snd)-
      (spectralHarmonicForm ell R z u.fst v.fst+spectralHarmonicForm ell R z u.snd v.snd)‖ ≤ _
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [hf.trans hfb,hs.trans hsb])

theorem spectralHarmonicPairForm_tendsto (ell : ℕ) (R : ℝ)
    (w : ℕ → SpectralHarmonicWeight R) (w₀ : SpectralHarmonicWeight R)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖(w n).density r-w₀.density r‖ ≤ δ n)
    (ha : ∀ n, ∀ᵐ r ∂spectralAngularMeasure R, ‖(w n).density r-w₀.density r‖ ≤ δ n)
    (u : ℕ → SpectralHarmonicPair ell R) (u₀ : SpectralHarmonicPair ell R)
    (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : SpectralHarmonicPair ell R →L[ℝ] ℝ,
      Tendsto (fun n => L (u n)) atTop (𝓝 (L u₀))) (v : SpectralHarmonicPair ell R) :
    Tendsto (fun n => spectralHarmonicPairForm ell R (w n) (u n) v) atTop
      (𝓝 (spectralHarmonicPairForm ell R w₀ u₀ v)) := by
  have he : Tendsto (fun n => spectralHarmonicPairForm ell R (w n) (u n) v-
      spectralHarmonicPairForm ell R w₀ (u n) v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => δ n*(6*M*‖v‖)) atTop (𝓝 0) from by
        simpa only [zero_mul] using hδ0.mul_const (6*M*‖v‖))
    calc
      _ ≤ 6*δ n*‖u n‖*‖v‖ := spectralHarmonicPairForm_difference_bound
        ell R (w n) w₀ (δ n) (hδ n) (hr n) (ha n) (u n) v
      _ ≤ 6*δ n*M*‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM n) (mul_nonneg (by norm_num) (hδ n)))
        (norm_nonneg v)
      _ = _ := by ring
  have hb := hweak ((spectralHarmonicPairForm ell R w₀).flip v)
  simpa only [ContinuousLinearMap.flip_apply,sub_add_cancel,zero_add] using he.add hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyWeakEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A weak limit of the penalized equations satisfies the limiting constrained equation. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralHarmonicPenalty_weak_equation (ell : ℕ) (R l : ℝ)
    (hl : 0 < l) (hlR : l < R) (w : ℕ → SpectralHarmonicWeight R)
    (w₀ : SpectralHarmonicWeight R) (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hwr : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖(w n).density r-w₀.density r‖ ≤ δ n)
    (hwa : ∀ n, ∀ᵐ r ∂spectralAngularMeasure R, ‖(w n).density r-w₀.density r‖ ≤ δ n)
    (p : ℕ → ℝ → ℝ) (hpm : ∀ n, AEStronglyMeasurable (p n) (radialPressureMeasure R))
    (hpb : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖p n r‖ ≤ 1) (a : ℕ → ℝ)
    (haway : ∀ d : ℝ, 0 < d → ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧
      Tendsto η atTop (𝓝 0) ∧ ∀ n, ∀ᵐ r ∂radialPressureMeasure R,
        l+d < r → ‖(a n)⁻¹*((w n).density r*p n r)‖ ≤ η n)
    (F : ℕ → StrongDual ℝ (SpectralHarmonicPair ell R))
    (F₀ : StrongDual ℝ (SpectralHarmonicPair ell R))
    (hF : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (F₀ v)))
    (u : ℕ → SpectralHarmonicPair ell R) (u₀ : SpectralHarmonicPair ell R)
    (M : ℝ) (hM : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : SpectralHarmonicPair ell R →L[ℝ] ℝ,
      Tendsto (fun n => L (u n)) atTop (𝓝 (L u₀)))
    (he : ∀ n v, spectralHarmonicPairForm ell R (w n) (u n) v+
      (a n)⁻¹*inner ℝ (spectralWeightedPressure R (w n) (p n) (hpm n) (hpb n)
        (spectralHarmonicFirstValue ell R (u n))) (spectralHarmonicFirstValue ell R v)=F n v) :
    ∀ v ∈ spectralHarmonicCoreSubspace ell R l, spectralHarmonicPairForm ell R w₀ u₀ v=F₀ v := by
  apply spectralHarmonicCore_equation_of_separated ell R l hl hlR w₀ u₀ F₀
  intro d hd v hv
  obtain ⟨η,hη,hη0,hηb⟩ := haway d hd
  have hv0 := (spectralHarmonicCore_mem ell R (l+d) v).mp hv
  have hV (n : ℕ) : ‖spectralHarmonicFirstValue ell R (u n)‖ ≤ M := by
    exact ((spectralHarmonicCoordinate_norms ell R (u n).fst).1.trans
      (WithLp.norm_fst_le _ (u n))).trans (hM n)
  have hP : Tendsto (fun n => (a n)⁻¹*inner ℝ
      (spectralWeightedPressure R (w n) (p n) (hpm n) (hpb n) (spectralHarmonicFirstValue ell R (u n)))
      (spectralHarmonicFirstValue ell R v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => M*(η n*‖spectralHarmonicFirstValue ell R v‖)) atTop (𝓝 0) from by
        simpa only [zero_mul,mul_zero] using tendsto_const_nhds.mul
          (hη0.mul_const ‖spectralHarmonicFirstValue ell R v‖))
    exact (spectralWeightedPressure_offCore_inner R (l+d) (a n) (η n) (w n)
      (p n) (hpm n) (hpb n) (hηb n) _ _ hv0).trans
      (mul_le_mul_of_nonneg_right (hV n) (mul_nonneg (hη n) (norm_nonneg _)))
  have hB := spectralHarmonicPairForm_tendsto ell R w w₀ δ hδ hδ0 hwr hwa u u₀ M hM hweak v
  have hsum := hB.add hP
  simp only [add_zero,he] at hsum
  exact tendsto_nhds_unique hsum (hF v)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedCoreWeak
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact observations of the weighted constrained inverse converge for weak inputs. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralHarmonicCoreInverse_weak_input (ell : ℕ) (R l : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (F : ℕ → StrongDual ℝ (SpectralHarmonicPair ell R))
    (F₀ : StrongDual ℝ (SpectralHarmonicPair ell R)) (M : ℝ) (hF : ∀ n, ‖F n‖ ≤ M)
    (hweak : ∀ L : StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] ℝ,
      Tendsto (fun n => L (F n)) atTop (𝓝 (L F₀))) :
    Tendsto (fun n => spectralHarmonicObservation ell R hR
      (spectralHarmonicCoreInverse ell R l w c hc hcr hca (F n))) atTop
      (𝓝 (spectralHarmonicObservation ell R hR
        (spectralHarmonicCoreInverse ell R l w c hc hcr hca F₀))) := by
  let T := spectralHarmonicCoreInverse ell R l w c hc hcr hca
  apply spectralHarmonicObservation_weakSequence ell R hR (fun n => T (F n)) (T F₀) (M/c)
  · intro n
    exact (spectralHarmonicCoreInverse_norm ell R l w c hc hcr hca (F n)).trans
      (div_le_div_of_nonneg_right (hF n) hc.le)
  · intro L
    exact hweak (L.comp T)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficient hypotheses for the singular pressure limit. All fields concern
the scalar coefficients; the inverse and its convergence are conclusions. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable def inverse (s : SpectralPenaltyFamily R l) (ell n : ℕ) :
    StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] SpectralHarmonicPair ell R :=
  spectralHarmonicPenaltyInverse ell R (s.weight n) s.lower s.lower_pos
    (s.radial_lower n) (s.angular_lower n) (s.pressure n) (s.pressure_measurable n)
    (s.pressure_bound n) (s.pressure_nonneg n) (s.scale n) (s.scale_pos n)

noncomputable def limitInverse (s : SpectralPenaltyFamily R l) (ell : ℕ) :
    StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] SpectralHarmonicPair ell R :=
  spectralHarmonicCoreInverse ell R l s.limitWeight s.lower s.lower_pos
    s.limit_radial_lower s.limit_angular_lower

theorem inverse_norm (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (F : StrongDual ℝ (SpectralHarmonicPair ell R)) : ‖s.inverse ell n F‖ ≤ ‖F‖/s.lower :=
  spectralHarmonicPenaltyInverse_norm ell R (s.weight n) s.lower s.lower_pos
    (s.radial_lower n) (s.angular_lower n) (s.pressure n) (s.pressure_measurable n)
    (s.pressure_bound n) (s.pressure_nonneg n) (s.scale n) (s.scale_pos n) F

theorem weak_limit_unique (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (F : ℕ → StrongDual ℝ (SpectralHarmonicPair ell R))
    (F₀ : StrongDual ℝ (SpectralHarmonicPair ell R)) (M : ℝ) (hF : ∀ n, ‖F n‖ ≤ M)
    (hF0 : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (F₀ v)))
    (u₀ : SpectralHarmonicPair ell R)
    (hu : ∀ L : SpectralHarmonicPair ell R →L[ℝ] ℝ,
      Tendsto (fun n => L (s.inverse ell n (F n))) atTop (𝓝 (L u₀))) :
    u₀=s.limitInverse ell F₀ := by
  have hb (n : ℕ) : ‖s.inverse ell n (F n)‖ ≤ M/s.lower :=
    (s.inverse_norm ell n (F n)).trans (div_le_div_of_nonneg_right (hF n) s.lower_pos.le)
  have hv := spectralHarmonicFirstValue_weakSequence ell R (hl.trans hlR)
    (fun n => s.inverse ell n (F n)) u₀ (M/s.lower) hb hu
  have hc := spectralHarmonicPenaltyInverse_core_limit ell R l s.corePressure s.corePressure_pos
    s.weight s.lower s.lower_pos s.radial_lower s.angular_lower s.pressure
    s.pressure_measurable s.pressure_bound s.pressure_nonneg s.scale s.scale_pos s.scale_zero
    F M hF s.pressure_weak u₀ hv
  have he := spectralHarmonicPenalty_weak_equation ell R l hl hlR s.weight s.limitWeight
    s.error s.error_nonneg s.error_zero s.radial_error s.angular_error s.pressure
    s.pressure_measurable s.pressure_bound s.scale s.pressure_away F F₀ hF0
    (fun n => s.inverse ell n (F n)) u₀ (M/s.lower) hb hu
    (fun n v => spectralHarmonicPenaltyInverse_equation ell R (s.weight n) s.lower s.lower_pos
      (s.radial_lower n) (s.angular_lower n) (s.pressure n) (s.pressure_measurable n)
      (s.pressure_bound n) (s.pressure_nonneg n) (s.scale n) (s.scale_pos n) (F n) v)
  exact spectralHarmonicCoreInverse_unique ell R l s.limitWeight s.lower s.lower_pos
    s.limit_radial_lower s.limit_angular_lower F₀ u₀ hc (fun v => he v v.property)

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyObservationLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Strong convergence of the compact observations for weakly varying loads. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DefocusingNLS
namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem observation_tendsto (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (F : ℕ → StrongDual ℝ (SpectralHarmonicPair ell R))
    (F₀ : StrongDual ℝ (SpectralHarmonicPair ell R)) (M : ℝ) (hF : ∀ n, ‖F n‖ ≤ M)
    (hF0 : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (F₀ v))) :
    Tendsto (fun n => spectralHarmonicObservation ell R (hl.trans hlR)
      (s.inverse ell n (F n))) atTop
      (𝓝 (spectralHarmonicObservation ell R (hl.trans hlR) (s.limitInverse ell F₀))) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (SpectralHarmonicPair ell R) :=
    spectralHarmonicPair_separable ell R
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let u := fun n => s.inverse ell (ns n) (F (ns n))
  have hb (n : ℕ) : ‖u n‖ ≤ M/s.lower :=
    (s.inverse_norm ell (ns n) (F (ns n))).trans
      (div_le_div_of_nonneg_right (hF (ns n)) s.lower_pos.le)
  obtain ⟨u₀,_,φ,hφ,hu⟩ := spectralRealHilbert_weak_subsequence u (M/s.lower) hb
  have hc := (s.reindex (ns ∘ φ) (hns.comp hφ.tendsto_atTop)).weak_limit_unique ell hl hlR
    (F ∘ ns ∘ φ) F₀ M (fun n => hF (ns (φ n)))
    (fun v => (hF0 v).comp (hns.comp hφ.tendsto_atTop)) u₀ hu
  refine ⟨φ,?_⟩
  have ho := spectralHarmonicObservation_weakSequence ell R (hl.trans hlR)
    (u ∘ φ) u₀ (M/s.lower) (fun n => hb (φ n)) hu
  change u₀=s.limitInverse ell F₀ at hc
  rw [hc] at ho
  exact ho

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyNormLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-penalized inverse converges in norm after compact observation,
as required by the constrained compact pencil. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DefocusingNLS
namespace SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable def observedInverse (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ) :
    StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] SpectralRadialObservationSpace R :=
  ((spectralHarmonicObservation ell R hR).restrictScalars ℝ).comp (s.inverse ell n)

noncomputable def observedLimitInverse (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) :
    StrongDual ℝ (SpectralHarmonicPair ell R) →L[ℝ] SpectralRadialObservationSpace R :=
  ((spectralHarmonicObservation ell R hR).restrictScalars ℝ).comp (s.limitInverse ell)

end SpectralPenaltyFamily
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

theorem circularSource_bound (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN0 : ∀ t, ‖N t 0‖ ≤ C)
    (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) (t : ℝ) :
    ‖N t (circularTailEvaluation v t)‖ ≤ L*‖v‖+C := by
  calc
    _ ≤ ‖N t (circularTailEvaluation v t)-N t 0‖+‖N t 0‖ := norm_le_norm_sub_add _ _
    _ ≤ L*‖circularTailEvaluation v t-0‖+C := add_le_add (hLip t _ _) (hN0 t)
    _ ≤ L*‖v‖+C := by
      rw [sub_zero]
      exact (add_le_add_iff_right C).mpr
        (mul_le_mul_of_nonneg_left (circularTailEvaluation_norm v t) hL)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical representatives and their exact completed-space test pairings. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable def penaltyComplexForm (s : SpectralPenaltyFamily R l) (ell n : ℕ)
    (u v : SpectralHarmonicPair ell R) : ℂ :=
  spectralHarmonicPairComplexForm ell R (s.weight n) u v+
    ((s.scale n)⁻¹ : ℝ)*inner ℂ
      (spectralWeightedPressure R (s.weight n) (s.pressure n)
        (s.pressure_measurable n) (s.pressure_bound n) (spectralHarmonicFirstValue ell R u))
      (spectralHarmonicFirstValue ell R v)

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactness and holomorphy also hold for the constrained limiting pencil. -/

open Filter Topology
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

attribute [local instance] OAI.DefocusingNLS.SpectralPenaltyFamily.coefficientSpaceNormed
noncomputable local instance pencilSpaceNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating the compact pencil preserves exactly the derivative
load used in the weak first-chain lift. -/

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable local instance derivativeCoefficientSpaceNormed (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance derivativePencilSpaceNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactPencilDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter derivatives of finite-power compact pencils. -/

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

attribute [local instance] OAI.DefocusingNLS.SpectralPenaltyFamily.compactDerivativeCoefficientNormed
noncomputable local instance compactDerivativePencilNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedClassicalSourcePencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual classical source pairs satisfy the differentiated finite-power compact pencil. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance classicalSourcePencilNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedCoefficientAction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient errors acting on the approximate outgoing columns.
Vanishing coefficient errors give vanishing normalized forcing. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def boundedCircularCoefficientAction (A B : ℝ →ᵇ ℂ) (Z : CircularTailSpace) :
    CircularTailSpace := by
  let N := fun t => circularCoefficientAction (A t) (B t) (circularTailEvaluation Z t)
  have hc : Continuous N := by
    dsimp [N,circularCoefficientAction,circularTailEvaluation]
    fun_prop
  have hb (t : ℝ) : ‖N t‖ ≤ (‖A‖+‖B‖)*‖Z‖ := by
    exact (circularCoefficientAction_norm _ _ _).trans
      (mul_le_mul (add_le_add (A.norm_coe_le_norm t) (B.norm_coe_le_norm t))
        (circularTailEvaluation_norm Z t) (norm_nonneg _) (by positivity))
  exact (BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (N t).1)
    hc.fst ((‖A‖+‖B‖)*‖Z‖) (fun t => (norm_fst_le (N t)).trans (hb t)),
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (N t).2)
    hc.snd ((‖A‖+‖B‖)*‖Z‖) (fun t => (norm_snd_le (N t)).trans (hb t)))

end DefocusingNLS

end OAI
end


