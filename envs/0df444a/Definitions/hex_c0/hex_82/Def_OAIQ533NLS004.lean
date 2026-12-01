-- Prove2me | Definitions.hex_c0.hex_82.Def_OAIQ533NLS004
-- name    : OAIQ533NLS004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T04:53:19.290173+00:00
-- url     : https://prove2.me/theorems/c0826f12-451b-56d1-8ed7-6f5f0942074d
-- title:
--   Definitions bundle OAIQ533NLS004 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 154 declarations of OpenAI's Lean: 53 definitions, 1 inductive type or structure, 10 instances and 90 theorems. The definitions and types are `OAI.DefocusingNLS.physicalPhase`, `OAI.DefocusingNLS.spectralTurningRoot`, `OAI.DefocusingNLS.spectralWKBAmplitude`, `OAI.DefocusingNLS.spectralWKBPhase`, `OAI.DefocusingNLS.spectralWKBValue`, `OAI.DefocusingNLS.spectralWeakPairing`, `OAI.DefocusingNLS.spectralWeightedCauchyEnergy`, `OAI.DefocusingNLS.spectralWeightedCircularFlux`, `OAI.DefocusingNLS.squaredHarmonicSchwartz`, `OAI.DefocusingNLS.squaredHarmonicTest`, `OAI.DefocusingNLS.stableBackward`, `OAI.DefocusingNLS.stableForward`, `OAI.DefocusingNLS.stableFrameAssembly`, `OAI.DefocusingNLS.stableFrameCoordinateSource`, `OAI.DefocusingNLS.stableFrameState`, `OAI.DefocusingNLS.stableGraphMap`, `OAI.DefocusingNLS.stableNormalizedCoordinate`, `OAI.DefocusingNLS.stableNormalizedFrame`, `OAI.DefocusingNLS.stablePairSequence`, `OAI.DefocusingNLS.torusCircularPotentialMeasure`, `OAI.DefocusingNLS.torusCompactWeightMeasure`, `OAI.DefocusingNLS.torusConjugationMeasure`, `OAI.DefocusingNLS.torusFourierTranslationMeasureSpace`, `OAI.DefocusingNLS.torusL2Coefficient`, `OAI.DefocusingNLS.torusL2CoefficientMeasureSpace`, `OAI.DefocusingNLS.torusL2Conjugation`, `OAI.DefocusingNLS.torusL2Product`, `OAI.DefocusingNLS.torusL2ProductMeasureSpace`, `OAI.DefocusingNLS.torusL2ProductValue`, `OAI.DefocusingNLS.torusPhysicalL2Measure`, `OAI.DefocusingNLS.torusPhysicalL2Value`, `OAI.circleMeasurableSpace`, `OAI.starSubalgebraCommCStarAlgebra`, `SpernerCube`, `SpernerCube.G`, `case_A`, `case_B`, `case_C`, `case_D`, `ccc_fun` and 14 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Linear_HomogeneousClassicalGenerator`, `DefocusingNLS_Linear_HomogeneousHarmonicTestSupport`, `DefocusingNLS_Linear_TorusCircularPotential`, `DefocusingNLS_Linear_TorusCompactWeightIntegral`, `DefocusingNLS_Linear_TorusConjugation`, `DefocusingNLS_Linear_TorusFourierTranslation`, `DefocusingNLS_Linear_TorusL2Coefficient`, `DefocusingNLS_Linear_TorusL2Product`, `DefocusingNLS_Linear_TorusPhysicalL2`, `DefocusingNLS_Nonlinear_StableGraphBackward`, `DefocusingNLS_Nonlinear_StableGraphContraction`, `DefocusingNLS_Nonlinear_StableGraphForward`, `DefocusingNLS_Nonlinear_StableGraphFrameBounds`, `DefocusingNLS_Nonlinear_StableGraphPointSources`, `DefocusingNLS_Nonlinear_StableGraphReconstruction`, `DefocusingNLS_Nonlinear_StableGraphSequence`, `DefocusingNLS_Nonlinear_StableGraphSourceIdentity`, `DefocusingNLS_Nonlinear_StableGraphWeightedSource`, `DefocusingNLS_Spectrum_SpectralLiouvilleWeightedEnergy`, `DefocusingNLS_Spectrum_SpectralLowerOrderOperator`, `DefocusingNLS_Spectrum_SpectralTurningRootConstruction`, `DefocusingNLS_Spectrum_SpectralWKBAmplitude`, `DefocusingNLS_Spectrum_SpectralWKBConstruction`, `DefocusingNLS_Spectrum_SpectralWKBFrame`, `DefocusingNLS_Spectrum_SpectralWeightedCircularEquation`, `apply_cubical_sperner`, `cubical_sperner`, `cubical_sperner_prep`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ533NLS007`; the statements `OAI_DefocusingNLS_radialMatchedSpectralMode_limit_zero_of_matching`, `OAI.DefocusingNLS.spectralCaseII_uniform_comparisons` and `OAI_DefocusingNLS_spectralMatched_uniform_shell_vanishing`; the proof of `OAI_DefocusingNLS_radialMatched_contour_spectral_stability`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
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
import Mathlib.Analysis.Normed.Group.InfiniteSum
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
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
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

section
-- module Solutions.OAIQ533NLS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousClassicalGenerator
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

noncomputable def physicalPhase (x ξ : E) : ℂ :=
  Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner_prep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option backward.isDefEq.respectTransparency false
open OAI

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

end simplex_child


section cases_ABCD


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

end cases_ABCD
end

section
-- module Solutions.OAIQ533NLS.cubical_sperner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI


open Classical



section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step
end

section
-- module Solutions.OAIQ533NLS.apply_cubical_sperner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_setOf_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTestSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact annular harmonic tests

A compact scalar test in the positive squared radius removes the apparent
singularity of a degree-zero angular extension at the origin.
-/

open Set Filter Topology
open scoped ContDiff SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def squaredHarmonicTest (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ) (x : E) : ℂ :=
  ψ (‖x‖ ^ 2) * Y x

theorem squaredHarmonicTest_contDiff (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ)
    (hs : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) :
    ContDiff ℝ ∞ (squaredHarmonicTest ψ Y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : (0 : ℝ) ∉ tsupport ψ := fun h => (lt_irrefl 0) (Set.mem_Ioi.mp (hs h))
    have he : (fun y : E => ψ (‖y‖ ^ 2)) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      have ht := (notMem_tsupport_iff_eventuallyEq.mp hz)
      have hn : Tendsto (fun y : E => ‖y‖ ^ 2) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun y : E => ‖y‖ ^ 2) := by fun_prop
        simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          hcont.tendsto (0 : E)
      exact ht.comp_tendsto hn
    have he' : squaredHarmonicTest ψ Y =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      filter_upwards [he] with y hy
      simp only [squaredHarmonicTest, hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he'
  · exact ((ψ.smooth ⊤).contDiffAt.comp x (contDiff_norm_sq ℝ).contDiffAt).mul (hY x hx)

theorem squaredHarmonicTest_hasCompactSupport (ψ : 𝓢(ℝ, ℂ))
    (hc : HasCompactSupport ψ) (Y : E → ℂ) :
    HasCompactSupport (squaredHarmonicTest ψ Y) := by
  obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max B 1))
  intro x hx
  have hψ : ψ (‖x‖ ^ 2) ≠ 0 := by
    intro hz
    exact hx (by simp [squaredHarmonicTest, hz])
  have hs := hB (‖x‖ ^ 2) (subset_tsupport ψ (Function.mem_support.mpr hψ))
  have hs' : ‖x‖ ^ 2 ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖))] using hs
  change dist x 0 ≤ max B 1
  rw [dist_zero_right]
  have hb := le_max_left B (1 : ℝ)
  have hb1 := le_max_right B (1 : ℝ)
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- The actual Schwartz test used in the Cartesian weak equation. -/
noncomputable def squaredHarmonicSchwartz (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) : 𝓢(E, ℂ) :=
  (squaredHarmonicTest_hasCompactSupport ψ hc Y).toSchwartzMap
    (squaredHarmonicTest_contDiff ψ Y hs hY)

@[simp] theorem squaredHarmonicSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (Y : E → ℂ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hY : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ Y x) (x : E) :
    squaredHarmonicSchwartz ψ Y hc hs hY x = ψ (‖x‖ ^ 2) * Y x := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusL2Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Multiplication of torus L² functions by continuous coefficients -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)
noncomputable local instance torusL2ProductMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusL2ProductProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem torusL2Product_memLp (V : C(T, ℂ)) (f : H) :
    MemLp (fun x => V x * f x) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c := ‖V‖)
    (V.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards [] with x
  change ‖V x * f x‖ ≤ ‖V‖ * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm V x) (norm_nonneg _)

noncomputable def torusL2ProductValue (V : C(T, ℂ)) (f : H) : H :=
  (torusL2Product_memLp V f).toLp (fun x => V x * f x)

theorem torusL2ProductValue_ae (V : C(T, ℂ)) (f : H) :
    torusL2ProductValue V f =ᵐ[volume] (fun x => V x * f x) := MemLp.coeFn_toLp _

theorem torusL2ProductValue_norm_le (V : C(T, ℂ)) (f : H) :
    ‖torusL2ProductValue V f‖ ≤ ‖V‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusL2ProductValue_ae V f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm V x) (norm_nonneg _)

noncomputable def torusL2Product (V : C(T, ℂ)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := torusL2ProductValue V
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [torusL2ProductValue_ae V (f + g), torusL2ProductValue_ae V f,
          torusL2ProductValue_ae V g, Lp.coeFn_add f g,
          Lp.coeFn_add (torusL2ProductValue V f) (torusL2ProductValue V g)] with x hfg hf hg ha hb
        rw [hfg, ha, hb]
        simp only [Pi.add_apply]
        rw [hf, hg, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [torusL2ProductValue_ae V (c • f), torusL2ProductValue_ae V f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (torusL2ProductValue V f)] with x hcf hf ha hb
        simp only [RingHom.id_apply]
        rw [hcf, ha, hb]
        simp only [Pi.smul_apply]
        rw [hf]
        simp only [smul_eq_mul]
        ring }
    ‖V‖ (torusL2ProductValue_norm_le V)

theorem torusL2Product_ae (V : C(T, ℂ)) (f : H) :
    torusL2Product V f =ᵐ[volume] (fun x => V x * f x) :=
  torusL2ProductValue_ae V f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusConjugation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical complex conjugation under the torus Fourier isometry -/

open MeasureTheory
open scoped ComplexConjugate

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)
noncomputable local instance torusConjugationMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance torusConjugationProbability_r8f0bc7_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusL2Conjugation : H →L[ℝ] H :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.compLpL 2 volume

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusCircularPotential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two physical multiplication blocks of the actual principal potential -/

open MeasureTheory

namespace DefocusingNLS

noncomputable local instance torusCircularPotentialMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

attribute [local irreducible] torusL2Product torusL2Conjugation


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusCompactWeightIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact weighted physical integration for a compactly supported torus coefficient -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

noncomputable local instance torusCompactWeightMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierTranslation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier translation is multiplication by the physical character -/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

noncomputable local instance torusFourierTranslationMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusL2Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous dependence of physical L² multiplication on its coefficient -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)
noncomputable local instance torusL2CoefficientMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance torusL2CoefficientProbability_r8f0bc7_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusL2Coefficient (f : H) : C(T, ℂ) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun V => torusL2Product V f
      map_add' := by
        intro V W
        apply Lp.ext
        filter_upwards [torusL2Product_ae (V + W) f,
          torusL2Product_ae V f, torusL2Product_ae W f,
          Lp.coeFn_add (torusL2Product V f) (torusL2Product W f)] with x h hV hW ha
        rw [h, ha]
        simp only [Pi.add_apply, ContinuousMap.add_apply]
        rw [hV, hW, add_mul]
      map_smul' := by
        intro c V
        apply Lp.ext
        filter_upwards [torusL2Product_ae (c • V) f,
          torusL2Product_ae V f, Lp.coeFn_smul c (torusL2Product V f)] with x h hV ha
        simp only [RingHom.id_apply]
        rw [h, ha]
        simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [hV, mul_assoc] }
    ‖f‖ (by
      intro V
      change ‖torusL2ProductValue V f‖ ≤ ‖f‖ * ‖V‖
      rw [mul_comm]
      exact torusL2ProductValue_norm_le V f)

@[simp] theorem torusL2Coefficient_apply (f : H) (V : C(T, ℂ)) :
    torusL2Coefficient f V = torusL2Product V f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusPhysicalL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical-volume normalization of the continuous torus L² realization -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
noncomputable local instance torusPhysicalL2Measure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusPhysicalL2Probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def torusPhysicalL2Value (L : ℝ) (f : C(T, ℂ)) : Lp ℂ 2 (volume : Measure T) :=
  ((2 * Real.pi * L) ^ 6 : ℝ) • f.toLp 2 volume ℂ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The weighted sequence space for the nonlinear stable graph

A bounded sequence records `2^n` times the physical perturbation.  Thus the
ambient sequence space is Banach without imposing an auxiliary completeness
assumption on decaying sequences.  These are supporting lemmas for `nl:graph`;
no spectral splitting or nonlinear evolution is assumed here.
-/

open Filter Topology

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stableSequence_geometric_source_bound (ε r : ℝ) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (hr' : 2 * r ≤ 1) (n : ℕ) :
    (2 : ℝ) ^ n * (ε * r ^ n) ≤ ε := by
  have hp : (2 * r) ^ n ≤ (1 : ℝ) := pow_le_one₀ (by positivity) hr'
  calc
    (2 : ℝ) ^ n * (ε * r ^ n) = ε * (2 * r) ^ n := by rw [mul_pow]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hp hε
    _ = ε := mul_one _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphBackward
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The convergent backward sum in the graph construction

The inverse unstable evolution only needs operator norm at most one.  The
factor `2⁻ʲ` from the weighted sequence space supplies summability, including
the neutral phase coordinate.  The bound is exactly the geometric cost two.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem stableBackward_term_bound (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n j : ℕ) :
    ‖(1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))‖ ≤
      (1 / 2 : ℝ) ^ j * ‖f‖ := by
  have hpow_all (i : ℕ) : ‖R ^ i‖ ≤ 1 := by
    induction i with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_def] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
    | succ i hi =>
        calc
          ‖R ^ (i + 1)‖ ≤ ‖R ^ i‖ * ‖R‖ := by rw [pow_succ]; exact norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hi hR (norm_nonneg _) (by norm_num)
          _ = 1 := one_mul _
  have hpow := hpow_all (j + 1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖(R ^ (j + 1)) (f (n + j))‖ ≤ ‖R ^ (j + 1)‖ * ‖f (n + j)‖ :=
      (R ^ (j + 1)).le_opNorm _
    _ ≤ 1 * ‖f‖ := mul_le_mul hpow (f.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
    _ = ‖f‖ := one_mul _

theorem stableBackward_summable (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n : ℕ) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ‖f‖)
  exact stableBackward_term_bound R hR f n

theorem stableBackward_sum_bound (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) (n : ℕ) :
    ‖∑' j : ℕ, (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))‖ ≤ 2 * ‖f‖ := by
  have hs : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * ‖f‖) (2 * ‖f‖) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ‖f‖ using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  exact (stableBackward_summable R hR f n).hasSum.norm_le_of_bounded hs
    (stableBackward_term_bound R hR f n)

/-- Negative backward solution of the normalized unstable recurrence. -/
noncomputable def stableBackward (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1)
    (f : ℕ →ᵇ E) : ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => -(∑' j : ℕ, (1 / 2 : ℝ) ^ j • (R ^ (j + 1)) (f (n + j))))
    (2 * ‖f‖) (fun n => by simpa using stableBackward_sum_bound R hR f n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphForward
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The forward part of the weighted graph map

In weighted coordinates the stable recurrence has a factor two.  Rescaling
the unstable coordinates by a fixed constant makes the mixed block small.
The resulting estimates use the product sup norm, equivalent to the sum
norm in the manuscript and complete on the same weighted sequences.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableForward_term_bound (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) (n : ℕ) :
    ‖(2 : ℝ) • (A n (w n) + B n (u n) + r n)‖ ≤
      2 * (a * ‖w‖ + b * ‖u‖ + ‖r‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ‖A n (w n) + B n (u n) + r n‖ ≤ ‖A n (w n)‖ + ‖B n (u n)‖ + ‖r n‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ a * ‖w‖ + b * ‖u‖ + ‖r‖ := by
      apply add_le_add _ (r.norm_coe_le_norm n)
      apply add_le_add
      · exact ((A n).le_opNorm _).trans
          (mul_le_mul (hA n) (w.norm_coe_le_norm n) (norm_nonneg _) ha)
      · exact ((B n).le_opNorm _).trans
          (mul_le_mul (hB n) (u.norm_coe_le_norm n) (norm_nonneg _) hb)

noncomputable def stableForward (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) : ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => match n with
      | 0 => w₀
      | j + 1 => (2 : ℝ) • (A j (w j) + B j (u j) + r j))
    (max ‖w₀‖ (2 * (a * ‖w‖ + b * ‖u‖ + ‖r‖)))
    (fun n => by
      cases n with
      | zero => exact le_max_left _ _
      | succ j =>
          exact (stableForward_term_bound A B a b ha hb hA hB w u r j).trans (le_max_right _ _))

@[simp] theorem stableForward_zero (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) :
    stableForward A B a b ha hb hA hB w₀ w u r 0 = w₀ := rfl

@[simp] theorem stableForward_succ (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (w₀ : E) (w : ℕ →ᵇ E) (u : ℕ →ᵇ F) (r : ℕ →ᵇ E) (n : ℕ) :
    stableForward A B a b ha hb hA hB w₀ w u r (n + 1) =
      (2 : ℝ) • (A n (w n) + B n (u n) + r n) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A Banach contraction for the forward/backward recurrence

All inputs are explicit estimates on the two linear blocks and the two
nonlinear remainder maps.  This is the recurrence lemma used by `nl:graph`,
not an assumption of the spectral splitting or the stable graph itself.
The mixed block is small after weighting the finite-dimensional coordinates.
-/

open Set Metric

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def stableGraphMap (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E)
    (hA : ∀ n, ‖A n‖ ≤ 1 / 8) (hB : ∀ n, ‖B n‖ ≤ 1 / 16)
    (R : F →L[ℝ] F) (hR : ‖R‖ ≤ 1) (w₀ : E)
    (N : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ E))
    (H : ((ℕ →ᵇ E) × (ℕ →ᵇ F)) → (ℕ →ᵇ F))
    (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) : (ℕ →ᵇ E) × (ℕ →ᵇ F) :=
  (stableForward A B (1 / 8) (1 / 16) (by norm_num) (by norm_num) hA hB
    w₀ x.1 x.2 (N x), stableBackward R hR (H x))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphReconstruction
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

noncomputable def stableFrameState (ζ : ℕ → F →L[ℝ] E) (w : ℕ → E) (u : ℕ → F)
    (n : ℕ) : E := w n + ζ n (u n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphFrameBounds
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

noncomputable def stableNormalizedFrame (K : ℝ) (ζ : F →L[ℝ] E) : F →L[ℝ] E :=
  K⁻¹ • ζ

noncomputable def stableNormalizedCoordinate (K : ℝ) (π : E →L[ℝ] F) : E →L[ℝ] F :=
  K • π

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphWeightedSource
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Endpoint remainders define bounded weighted sequence sources

The zero-data remainder decays geometrically along the expanding radii.
Pointwise Lipschitz bounds on a small state ball therefore give a bounded
Lipschitz map on the weighted sequence ball.  The extension outside that
ball is used only to supply a total function to the local contraction.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

section Pair

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Package the stable and unstable weighted coordinates into one sequence. -/
noncomputable def stablePairSequence (x : (ℕ →ᵇ E) × (ℕ →ᵇ F)) : ℕ →ᵇ E × F :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => (x.1 n, x.2 n)) ‖x‖
    (fun n => by
      change max ‖x.1 n‖ ‖x.2 n‖ ≤ ‖x‖
      exact max_le ((x.1.norm_coe_le_norm n).trans (norm_fst_le x))
        ((x.2.norm_coe_le_norm n).trans (norm_snd_le x)))

end Pair

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphSourceIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact values of the weighted graph sources

The bounded extension used outside the sequence ball has no effect on its
fixed point. Removing the geometric weight recovers the actual pointwise
nonlinear source on that ball.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def stableFrameAssembly (ζ : F →L[ℝ] E) : E × F →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E F + ζ.comp (ContinuousLinearMap.snd ℝ E F)

@[simp] theorem stableFrameAssembly_apply (ζ : F →L[ℝ] E) (v : E × F) :
    stableFrameAssembly ζ v = v.1 + ζ v.2 := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphPointSources
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual projected point sources on weighted pair sequences

These definitions package the nonlinear remainder and the linear coordinate
commutation defect. The extension is only outside the fixed sequence ball;
inside that ball their values are exactly the endpoint sources.
-/

open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def stableFrameCoordinateSource
    (ζ : ℕ → F →L[ℝ] E) (π : ℕ → E →L[ℝ] F)
    (A : ℕ → E →L[ℝ] E) (D : F →L[ℝ] F) (h : ℕ → E → E)
    (n : ℕ) (v : E × F) : F :=
  ((π (n + 1)).comp (A n) - D.comp (π n)) (stableFrameAssembly (ζ n) v) +
    π (n + 1) (h n (stableFrameAssembly (ζ n) v))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The lower-order weak operator from volume and boundary observations.
The two real multipliers are the mass and weighted radial flux. The boundary
operator contains the outgoing Robin matrix and its transport correction. -/

open InnerProductSpace
namespace DefocusingNLS

noncomputable def spectralWeakPairing {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : E) (z : (F × F) × (ℂ × ℂ)) : ℂ :=
      (inner ℂ (V θ).1 (Q z.1.1)+inner ℂ (V θ).2 (Q z.1.2))+
      (c-ζ)*(inner ℂ (V θ).1 (Q z.1.2)-inner ℂ (V θ).2 (Q z.1.1))+
      (inner ℂ (D θ).1 (A z.1.2)-inner ℂ (D θ).2 (A z.1.1))+
      (inner ℂ (T θ).1 (B z.2).1+inner ℂ (T θ).2 (B z.2).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedCircularEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical circular equation obtained from the weighted divergence flux. -/

namespace DefocusingNLS

noncomputable def spectralWeightedCircularFlux (σ : ℂ) (μ A : ℝ → ℝ)
    (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)^11*((μ r : ℂ)*deriv u r+σ*Complex.I*(A r : ℂ)*u r)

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

noncomputable def spectralWeightedCauchyEnergy (omega : ℝ) (f g : ℝ → ℂ) (r : ℝ) : ℝ :=
  omega*(‖f r‖^2+‖g r‖^2)+‖deriv f r‖^2+‖deriv g r‖^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRootConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Explicit construction of the unique positive turning radius and its
Airy scale for the actual radial frequency. -/

namespace DefocusingNLS

noncomputable def spectralTurningRoot (h b eta omega : ℝ) : ℝ :=
  Real.sqrt (8*(Real.sqrt ((b-h*omega)^2+(eta+99/4)/4)-(b-h*omega)))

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

noncomputable def spectralWKBValue (a S : ℂ) : ℂ := a*Complex.exp S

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

noncomputable def spectralWKBAmplitude (R : ℝ) (a₀ : ℂ) (p v : ℝ → ℂ) (r : ℝ) : ℂ :=
  a₀*Complex.exp (∫ t in R..r, -(v t/(2*p t)))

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

noncomputable def spectralWKBPhase (R : ℝ) (chi : ℂ) (p : ℝ → ℂ) (r : ℝ) : ℂ :=
  chi*(∫ t in R..r, p t)

end DefocusingNLS

end OAI
end


