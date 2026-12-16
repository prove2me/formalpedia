-- Prove2me | Definitions.hex_9b.hex_67.Def_OAIQ846ER030
-- name    : OAIQ846ER030
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:30:48.203175+00:00
-- url     : https://prove2.me/theorems/9b677930-bbca-522e-819a-b833b52a5e49
-- title:
--   Definitions bundle OAIQ846ER030 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 796 declarations of OpenAI's Lean: 385 definitions, 12 inductive types or structures, 3 instances and 396 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrlZone`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_103`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_104`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_108`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_109`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_112`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_113`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_115`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_118`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_120`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_121`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_123`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_126`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_127`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_128`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_129`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_131`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_134`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_135`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_136`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_137`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_138`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_139`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_140`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_141`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_143`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_144`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_145`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_147`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_148`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec95076_3317_1_149` and 357 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Transfer_Compactness`, `ExtendedRiemannHypothesis_Activation_Transfer_Raw`, `ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra`, `ExtendedRiemannHypothesis_Resonance_Integration_Foundation`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_TensorRate_BaseChange`, `ExtendedRiemannHypothesis_TensorRate_Basic`, `ExtendedRiemannHypothesis_TensorRate_Comparison`, `ExtendedRiemannHypothesis_TensorRate_Convexity`, `ExtendedRiemannHypothesis_TensorRate_CopyLaw`, `ExtendedRiemannHypothesis_TensorRate_Copy_Basic`, `ExtendedRiemannHypothesis_TensorRate_Copy_Estimates`, `ExtendedRiemannHypothesis_TensorRate_Copy_Mask`, `ExtendedRiemannHypothesis_TensorRate_Crossing`, `ExtendedRiemannHypothesis_TensorRate_Distance`, `ExtendedRiemannHypothesis_TensorRate_Entropy`, `ExtendedRiemannHypothesis_TensorRate_FlatLaw`, `ExtendedRiemannHypothesis_TensorRate_NoFork`, `ExtendedRiemannHypothesis_TensorRate_Normalization`, `ExtendedRiemannHypothesis_TensorRate_Placement`, `ExtendedRiemannHypothesis_TensorRate_PriceLaws`, `ExtendedRiemannHypothesis_TensorRate_Restriction`, `ExtendedRiemannHypothesis_TensorRate_Wiring`, `Transcendence_Schanuel_TensorPrice_Basic`, `Transcendence_Schanuel_TensorPrice_Labels`.
--
--   **Imports.** It imports the bundles `OAIQ846ER013`, `OAIQ846ER014`, `OAIQ846ER015`, `OAIQ846ER016` and `OAIQ846ER017` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER036`, `OAIQ846ER037` and `OAIQ846ER038`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl_dominates_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.correct_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.compare_masks_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.binary_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl_dominates_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846` and `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Zorn
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_e0.hex_88.Def_OAIQ846ER013
import Definitions.hex_1c.hex_d1.Def_OAIQ846ER014
import Definitions.hex_ca.hex_c2.Def_OAIQ846ER015
import Definitions.hex_60.hex_cf.Def_OAIQ846ER016
import Definitions.hex_52.hex_af.Def_OAIQ846ER017

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Raw
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing from a spectral ring to a virtual spectral algebra

For the transfer argument, we'll obtain spectra initially on a ring. Their zero kernel
(the ideal of elements with empty last spectrum) need not be trivial. This file isolates
the quotient step. We'll apply it once, directly on a ring of suitable *sequences* of signals;
thus we don't have to form an explicit quotient at each ultraproduct index.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/-- Common spectral structure in the compactness argument, both before and after passage to
the limit. -/
structure Spectra (π : R →+* k) (L : Type) (m : ℕ) (B : Type) [CommRing B] where
  label : (L → R) →+* B
  spec : ℕ → B → Set Momentum
  spec_bot (x : B) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : B} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : B} : spec i x ⊆ spec m x
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : B) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_scalar (i : ℕ) (c : R) (x : B) : spec i (label (fun _ => c) * x) ⊆ spec i x
  spec_kernel {f : L → R} (h : π ∘ f = 0) : spec m (label f) = ∅

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_Compactness
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness argument for transfer from virtual spectral algebras

If the requested tag in Theorem r:interface can't be certified, after *any* inexpensive
program there is a failure. We will realize finite stages of an algebra by such programs,
then obtain a genuine virtual spectral algebra with a failing tag as their limit.

This file proves the passage to the limit. It is independent of programs, prices and tags
on Bose systems. It's a variant of §"A limiting algebra of counterexamples" in which
we develop finite pools of elements stage by stage, rather than working with term syntax.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/-- Which failure to arrange, subject to which closed constraints. -/
structure Problem (R L : Type) where
  D : Set Momentum
  closed : IsClosed D
  z : L → R
  n : ℕ
  /-- Constraint on `Q` in the spectrum (at given label and tag), as a function of the
  momentum `P` of the failure. -/
  constraint : (L → R) → ℕ → Momentum → Momentum → Prop
  closed_constraint (f : L → R) (i : ℕ) :
    IsClosed {p : Momentum × Momentum | constraint f i p.1 p.2}

/-- A cut with positive threshold. -/
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b

/-- Neither point is strictly right of a cut for which the other is strictly left. -/
def Close (C : Finset Cut) (X Y : Momentum) : Prop :=
  ∀ c ∈ C, (X.coord c.u ≤ c.b ∧ Y.coord c.u ≤ c.b) ∨
    (c.b ≤ X.coord c.u ∧ c.b ≤ Y.coord c.u)

/-- A stage of the compactness argument.

For each specified arrangement of cuts, we want spectra and an increasing sequence of
"pools" of elements, eventually containing any given labels. Below a given depth, each pool
must support the following operations:

* Sum, negation, product, giving elements in the next pool.
* For each cut, splitting with spectra confined to the open sides, giving elements in the
  next pool.

We also require the product axiom to hold approximately on these pools.
-/
structure Stage (π : R →+* k) (m : ℕ) (p : Problem R L)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R)) where
  B : Type
  [ring : CommRing B]
  s : Spectra π L m B
  P : Momentum
  mem : P ∈ p.D
  fail : P ∈ s.spec p.n (s.label p.z)
  respects (f : L → R) (i : ℕ) (Q : Momentum) (h : Q ∈ s.spec i (s.label f)) :
    p.constraint f i P Q
  pool : ℕ → Set B
  mono : Monotone pool
  base (f : L → R) (h : f ∈ F) : s.label f ∈ pool 0
  operations (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j) :
    -x ∈ pool (j + 1) ∧ x + y ∈ pool (j + 1) ∧ x * y ∈ pool (j + 1)
  split (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool (j + 1), ∃ z ∈ pool (j + 1),
      y + z = x ∧ s.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      s.spec m z ⊆ {X | c.b < X.coord c.u}
  product (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j)
      (i : ℕ) (P : Momentum) (hp : P ∈ s.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0))

attribute [instance] Stage.ring

/-- A net of stages, growing to cover all finite requirements. -/
structure Net (π : R →+* k) (m : ℕ) (p : Problem R L) where
  I : Type
  U : Ultrafilter I
  d : I → ℕ
  C : I → Finset Cut
  F : I → Finset (L → R)
  large (j : ℕ) : ∀ᶠ i in U, j < d i
  cut (u : Plane) (b : ℝ) (hb : 0 ≤ b) : ∃ c : I → Cut,
    Tendsto (fun i => (c i).b) U (𝓝 b) ∧
    (∀ i, (c i).u = u) ∧ ∀ᶠ i in U, c i ∈ C i
  labels (f : L → R) : ∀ᶠ i in U, f ∈ F i
  st (i : I) : Stage π m p (d i) (C i) (F i)

variable {p : Problem R L}

namespace Net

variable (N : Net π m p)

/-- Representative sequences of bounded complexity. -/
def Bounded (x : ∀ i, (N.st i).B) : Prop :=
  ∃ j, ∀ᶠ i in N.U, x i ∈ (N.st i).pool j

lemma bounded_label (f : L → R) : N.Bounded (fun i => (N.st i).s.label f) :=
  ⟨0, (N.labels f).mono fun i hi => (N.st i).base f hi⟩

lemma both {x y : ∀ i, (N.st i).B} (hx : N.Bounded x) (hy : N.Bounded y) :
    ∃ j, ∀ᶠ i in N.U, j < N.d i ∧
      x i ∈ (N.st i).pool j ∧ y i ∈ (N.st i).pool j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, N.large (max a b)] with i hx hy hd
  exact ⟨hd, (N.st i).mono (le_max_left ..) hx, (N.st i).mono (le_max_right ..) hy⟩

/-- Boundedness is stable under ring operations by design of the pools. -/
def ring : Subring (∀ i, (N.st i).B) where
  carrier := {x | N.Bounded x}
  zero_mem' := by simpa using! N.bounded_label 0
  one_mem' := by simpa using! N.bounded_label 1
  neg_mem' hx := by
    obtain ⟨j, h⟩ := N.both hx hx
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).1⟩
  add_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.1⟩
  mul_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.2⟩

def spectra : Spectra π L m N.ring where
  label := (RingHom.pi (fun i => (N.st i).s.label)).codRestrict _ N.bounded_label
  spec j x := ulim N.U (fun i => (N.st i).s.spec j (x.val i))
  spec_bot x := ulim.empty (.of_forall fun i => (N.st i).s.spec_bot _)
  spec_mono h x := ulim.mono (.of_forall fun i => (N.st i).s.spec_mono h)
  spec_subset_last j x := ulim.mono (.of_forall fun i => (N.st i).s.spec_subset_last _)
  spec_one_subset := ulim.subset_closed isClosed_singleton
    (.of_forall fun i => (N.st i).s.spec_one_subset)
  spec_add j x y := by
    rw [← ulim.union]
    exact ulim.mono (.of_forall fun i => (N.st i).s.spec_add j (x.val i) (y.val i))
  spec_scalar j c x := ulim.mono (.of_forall fun i => (N.st i).s.spec_scalar j c (x.val i))
  spec_kernel h := ulim.empty (.of_forall fun i => (N.st i).s.spec_kernel h)

/-! ### Obtaining spectral splittings -/

/-! ### Obtaining the product rule -/

end Net

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

lemma spec_sub (i : ℕ) (x y : A) :
    A.spec i (x - y) ⊆ A.spec i x ∪ A.spec i y := by
  simpa only [sub_eq_add_neg, spec_neg] using A.spec_add i x (-y)

variable {A}

lemma Pass.sub (hx : A.Pass i x P) (hy : A.Pass i y P) : A.Pass i (x - y) P :=
  fun hp => (A.spec_sub i x y hp).elim hx hy

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Integration_Foundation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds.
-/

section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-!
## Arithmetic of the initial labels

We run a pulse on three independent labels (subsequently the label
set will be extended many times). Two labels are vectors of independent
digits, the third is a permutation of lanes. We encode the digit
vectors by one vector of pairs (lead, full) of algebraic integers
using fixed representatives.

See "Input and assigned degree" in the pulse construction. In particular:

* Low and high pulses are built the same way. In the high case we won't
  use the second digit label or the second component.
* We don't store all coefficients of the paper's polynomial, just the
  leading signal and full value at `α`.
-/

/-!
## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions.
-/

open Primes

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}

/-- Parameters tuned to a digit. -/
structure Tuned (p : Params Q.q) (d : Digit s) : Prop where
  prime_large : 10 ^ 6 ≤ Q.q
  B : p.B = d.R
  k : p.k = if d.low then s.m else Q.q
  input : Initial.height Q ≤ Real.log p.B
  input_le : Initial.height Q ≤ s.b
  prime_le : (Q.q : ℝ) ≤ Real.log p.B
  secant : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

theorem ec95076_3317_1_23 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LE.le Real Real.instLE (ec95076_3317_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_3317_1_5 q p)

@[reducible] noncomputable def ec95076_3317_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_22

@[reducible] noncomputable def ec95076_3317_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_22

@[reducible] noncomputable def ec95076_3317_1_33 :
    Nat :=
  ec95076_3317_1_26 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_34 :
    Nat :=
  ec95076_3317_1_28 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_36 :
    Nat :=
  Nat.mul (nat_lit 10000) ec95076_3317_1_33

@[reducible] noncomputable def ec95076_3317_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_3317_1_34

@[reducible] noncomputable def ec95076_3317_1_39 :
    Nat :=
  ec95076_3317_1_28 ec95076_3317_1_0

@[reducible] noncomputable def ec95076_3317_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_35

@[reducible] noncomputable def ec95076_3317_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_35

@[reducible] noncomputable def ec95076_3317_1_45 :
    Nat :=
  ec95076_3317_1_42 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_47 :
    Nat :=
  ec95076_3317_1_41 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_43

@[reducible] noncomputable def ec95076_3317_1_51 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec95076_3317_1_38

@[reducible] noncomputable def ec95076_3317_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_43

@[reducible] noncomputable def ec95076_3317_1_53 :
    Nat :=
  ec95076_3317_1_52 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_54 :
    Nat :=
  ec95076_3317_1_41 ec95076_3317_1_2

@[reducible] noncomputable def ec95076_3317_1_55 :
    Nat :=
  ec95076_3317_1_42 ec95076_3317_1_2

@[reducible] noncomputable def ec95076_3317_1_57 :
    Nat :=
  ec95076_3317_1_50 (nat_lit 1)

theorem ec95076_3317_1_58 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_3317_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LE.le Real Real.instLE (ec95076_3317_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_3317_1_23 q p ec95076_3317_1_15 (@Eq.refl Bool Bool.true)).2

theorem ec95076_3317_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_3317_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_5 q p) → @LE.le Real Real.instLE (ec95076_3317_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_3317_1_23 q p ec95076_3317_1_21 (@Eq.refl Bool Bool.true)).2

@[reducible] noncomputable def ec95076_3317_1_61 :
    Nat :=
  ec95076_3317_1_50 ec95076_3317_1_1

@[reducible] noncomputable def ec95076_3317_1_62 :
    Nat :=
  ec95076_3317_1_41 ec95076_3317_1_20

@[reducible] noncomputable def ec95076_3317_1_64 :
    Nat :=
  ec95076_3317_1_42 ec95076_3317_1_20

@[reducible] noncomputable def ec95076_3317_1_65 :
    Nat :=
  ec95076_3317_1_52 ec95076_3317_1_16

@[reducible] noncomputable def ec95076_3317_1_66 :
    Nat :=
  ec95076_3317_1_41 ec95076_3317_1_32

@[reducible] noncomputable def ec95076_3317_1_67 :
    Nat :=
  ec95076_3317_1_42 ec95076_3317_1_32

@[reducible] noncomputable def ec95076_3317_1_68 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_3317_1_64

@[reducible] noncomputable def ec95076_3317_1_69 :
    Nat :=
  ec95076_3317_1_50 ec95076_3317_1_16

@[reducible] noncomputable def ec95076_3317_1_71 :
    Nat :=
  ec95076_3317_1_50 ec95076_3317_1_31

@[reducible] noncomputable def ec95076_3317_1_72 :
    Nat :=
  Nat.add ec95076_3317_1_36 ec95076_3317_1_39

@[reducible] noncomputable def ec95076_3317_1_75 :
    Nat :=
  ec95076_3317_1_52 ec95076_3317_1_31

@[reducible] noncomputable def ec95076_3317_1_82 :
    Nat :=
  ec95076_3317_1_50 ec95076_3317_1_37

@[reducible] noncomputable def ec95076_3317_1_83 :
    Nat :=
  ec95076_3317_1_52 ec95076_3317_1_37

theorem ec95076_3317_1_85 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_3317_1_78 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3317_1_78 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_78 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_3317_1_78 q p))) (And (@LT.lt Real Real.instLT (ec95076_3317_1_78 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_3317_1_78 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3317_1_78 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_3317_1_78 q p))) (@LE.le Real Real.instLE (ec95076_3317_1_78 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_3317_1_78 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_3317_1_78 q p)

@[reducible] noncomputable def ec95076_3317_1_88 :
    Nat → Nat :=
  Nat.add ec95076_3317_1_82

@[reducible] noncomputable def ec95076_3317_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_98

@[reducible] noncomputable def ec95076_3317_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_98

@[reducible] noncomputable def ec95076_3317_1_101 :
    Nat :=
  ec95076_3317_1_99 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_102 :
    Nat :=
  Nat.add ec95076_3317_1_53 ec95076_3317_1_61

@[reducible] noncomputable def ec95076_3317_1_103 :
    Nat :=
  ec95076_3317_1_100 (nat_lit 1)

@[reducible] noncomputable def ec95076_3317_1_104 :
    Nat :=
  Nat.add ec95076_3317_1_55 ec95076_3317_1_62

@[reducible] noncomputable def ec95076_3317_1_107 :
    Nat :=
  Nat.add ec95076_3317_1_54 ec95076_3317_1_67

@[reducible] noncomputable def ec95076_3317_1_108 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_3

@[reducible] noncomputable def ec95076_3317_1_109 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_3317_1_101

@[reducible] noncomputable def ec95076_3317_1_111 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_3

@[reducible] noncomputable def ec95076_3317_1_112 :
    Nat :=
  ec95076_3317_1_6 ec95076_3317_1_104

@[reducible] noncomputable def ec95076_3317_1_113 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_17

@[reducible] noncomputable def ec95076_3317_1_114 :
    Nat :=
  Nat.mul (nat_lit 1) ec95076_3317_1_111

@[reducible] noncomputable def ec95076_3317_1_115 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_17

@[reducible] noncomputable def ec95076_3317_1_116 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_3317_1_108

@[reducible] noncomputable def ec95076_3317_1_118 :
    Nat :=
  ec95076_3317_1_10 ec95076_3317_1_109

@[reducible] noncomputable def ec95076_3317_1_120 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_30

@[reducible] noncomputable def ec95076_3317_1_121 :
    Nat :=
  Nat.add ec95076_3317_1_68 ec95076_3317_1_66

@[reducible] noncomputable def ec95076_3317_1_122 :
    Nat :=
  ec95076_3317_1_88 ec95076_3317_1_57

@[reducible] noncomputable def ec95076_3317_1_123 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_30

@[reducible] noncomputable def ec95076_3317_1_126 :
    Nat :=
  Nat.add ec95076_3317_1_122 (nat_lit 0)

@[reducible] noncomputable def ec95076_3317_1_127 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_3317_1_120

@[reducible] noncomputable def ec95076_3317_1_128 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_40

@[reducible] noncomputable def ec95076_3317_1_129 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_40

@[reducible] noncomputable def ec95076_3317_1_131 :
    Nat :=
  Nat.add ec95076_3317_1_69 ec95076_3317_1_75

@[reducible] noncomputable def ec95076_3317_1_134 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_48

@[reducible] noncomputable def ec95076_3317_1_135 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_48

@[reducible] noncomputable def ec95076_3317_1_136 :
    Nat :=
  Nat.add ec95076_3317_1_83 ec95076_3317_1_65

@[reducible] noncomputable def ec95076_3317_1_137 :
    Nat :=
  ec95076_3317_1_6 ec95076_3317_1_131

@[reducible] noncomputable def ec95076_3317_1_138 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_56

@[reducible] noncomputable def ec95076_3317_1_139 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_56

@[reducible] noncomputable def ec95076_3317_1_140 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_3317_1_135

@[reducible] noncomputable def ec95076_3317_1_141 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_3317_1_134

@[reducible] noncomputable def ec95076_3317_1_143 :
    Nat :=
  ec95076_3317_1_6 ec95076_3317_1_136

@[reducible] noncomputable def ec95076_3317_1_144 :
    Nat :=
  Nat.add ec95076_3317_1_45 ec95076_3317_1_107

@[reducible] noncomputable def ec95076_3317_1_145 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_60

@[reducible] noncomputable def ec95076_3317_1_147 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_60

@[reducible] noncomputable def ec95076_3317_1_148 :
    Nat :=
  Nat.mul (nat_lit 20) ec95076_3317_1_147

@[reducible] noncomputable def ec95076_3317_1_149 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_70

@[reducible] noncomputable def ec95076_3317_1_151 :
    Nat :=
  Nat.mul (nat_lit 3) ec95076_3317_1_145

@[reducible] noncomputable def ec95076_3317_1_152 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_70

@[reducible] noncomputable def ec95076_3317_1_153 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_3317_1_145

@[reducible] noncomputable def ec95076_3317_1_154 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_73

@[reducible] noncomputable def ec95076_3317_1_155 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_73

@[reducible] noncomputable def ec95076_3317_1_157 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_80

@[reducible] noncomputable def ec95076_3317_1_158 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_80

@[reducible] noncomputable def ec95076_3317_1_160 :
    Nat :=
  ec95076_3317_1_88 ec95076_3317_1_102

@[reducible] noncomputable def ec95076_3317_1_161 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_93

@[reducible] noncomputable def ec95076_3317_1_162 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_93

@[reducible] noncomputable def ec95076_3317_1_168 :
    Nat :=
  ec95076_3317_1_100 ec95076_3317_1_95

@[reducible] noncomputable def ec95076_3317_1_169 :
    Nat :=
  ec95076_3317_1_99 ec95076_3317_1_95

theorem ec95076_3317_1_170 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166

theorem ec95076_3317_1_171 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166

theorem ec95076_3317_1_173 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166 ec95076_3317_1_22 ec95076_3317_1_166 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166

@[reducible] noncomputable def ec95076_3317_1_175 :
    Nat :=
  Nat.add ec95076_3317_1_103 ec95076_3317_1_111

@[reducible] noncomputable def ec95076_3317_1_178 :
    Nat :=
  ec95076_3317_1_10 ec95076_3317_1_175

@[reducible] noncomputable def ec95076_3317_1_180 :
    Nat :=
  Nat.add ec95076_3317_1_108 ec95076_3317_1_123

@[reducible] noncomputable def ec95076_3317_1_181 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3327)) ec95076_3317_1_180

@[reducible] noncomputable def ec95076_3317_1_182 :
    Nat :=
  Nat.add ec95076_3317_1_116 ec95076_3317_1_141

@[reducible] noncomputable def ec95076_3317_1_183 :
    Nat :=
  Nat.add ec95076_3317_1_127 ec95076_3317_1_128

@[reducible] noncomputable def ec95076_3317_1_184 :
    Nat :=
  Nat.add ec95076_3317_1_138 ec95076_3317_1_114

@[reducible] noncomputable def ec95076_3317_1_186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12)) ec95076_3317_1_182

@[reducible] noncomputable def ec95076_3317_1_187 :
    Nat :=
  Nat.add ec95076_3317_1_121 ec95076_3317_1_144

@[reducible] noncomputable def ec95076_3317_1_188 :
    Nat :=
  Nat.add ec95076_3317_1_140 ec95076_3317_1_129

@[reducible] noncomputable def ec95076_3317_1_189 :
    Nat :=
  ec95076_3317_1_4 ec95076_3317_1_188

@[reducible] noncomputable def ec95076_3317_1_190 :
    Nat :=
  Nat.add ec95076_3317_1_137 ec95076_3317_1_143

@[reducible] noncomputable def ec95076_3317_1_192 :
    Nat :=
  Nat.add ec95076_3317_1_139 ec95076_3317_1_153

@[reducible] noncomputable def ec95076_3317_1_193 :
    Nat :=
  Nat.add ec95076_3317_1_113 ec95076_3317_1_169

@[reducible] noncomputable def ec95076_3317_1_194 :
    Nat :=
  Nat.add ec95076_3317_1_160 ec95076_3317_1_126

@[reducible] noncomputable def ec95076_3317_1_195 :
    Nat :=
  ec95076_3317_1_9 ec95076_3317_1_192

@[reducible] noncomputable def ec95076_3317_1_196 :
    Nat :=
  ec95076_3317_1_4 ec95076_3317_1_193

@[reducible] noncomputable def ec95076_3317_1_197 :
    Nat :=
  Nat.add ec95076_3317_1_154 ec95076_3317_1_149

@[reducible] noncomputable def ec95076_3317_1_198 :
    Nat :=
  Nat.add ec95076_3317_1_155 ec95076_3317_1_151

@[reducible] noncomputable def ec95076_3317_1_201 :
    Nat :=
  Nat.add ec95076_3317_1_148 ec95076_3317_1_158

@[reducible] noncomputable def ec95076_3317_1_202 :
    Nat :=
  Nat.add ec95076_3317_1_157 ec95076_3317_1_152

@[reducible] noncomputable def ec95076_3317_1_203 :
    Nat :=
  ec95076_3317_1_9 ec95076_3317_1_198

@[reducible] noncomputable def ec95076_3317_1_204 :
    Nat :=
  ec95076_3317_1_9 ec95076_3317_1_197

@[reducible] noncomputable def ec95076_3317_1_206 :
    Nat :=
  Nat.add ec95076_3317_1_168 ec95076_3317_1_145

@[reducible] noncomputable def ec95076_3317_1_207 :
    Nat :=
  ec95076_3317_1_9 ec95076_3317_1_201

@[reducible] noncomputable def ec95076_3317_1_208 :
    Nat :=
  Nat.add ec95076_3317_1_118 ec95076_3317_1_178

@[reducible] noncomputable def ec95076_3317_1_209 :
    Nat :=
  ec95076_3317_1_4 ec95076_3317_1_206

@[reducible] noncomputable def ec95076_3317_1_210 :
    Nat :=
  Nat.add ec95076_3317_1_183 ec95076_3317_1_115

@[reducible] noncomputable def ec95076_3317_1_212 :
    Nat :=
  ec95076_3317_1_4 ec95076_3317_1_210

@[reducible] noncomputable def ec95076_3317_1_213 :
    Nat :=
  Nat.add ec95076_3317_1_161 ec95076_3317_1_184

@[reducible] noncomputable def ec95076_3317_1_215 :
    Nat :=
  ec95076_3317_1_9 ec95076_3317_1_213

@[reducible] noncomputable def ec95076_3317_1_217 :
    Nat :=
  Nat.add ec95076_3317_1_202 ec95076_3317_1_162

@[reducible] noncomputable def ec95076_3317_1_218 :
    Nat :=
  ec95076_3317_1_9 ec95076_3317_1_217

theorem ec95076_3317_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_35 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)

theorem ec95076_3317_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)

theorem ec95076_3317_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)

theorem ec95076_3317_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_35 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)

theorem ec95076_3317_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_222 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_222 q p l i P) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_222 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_3317_1_222 q p l i P)

theorem ec95076_3317_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_222 q p l i P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_222 q p l i P) y l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_222 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_3317_1_222 q p l i P)

theorem ec95076_3317_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_222 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_222 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_222 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_3317_1_222 q p l i P)

theorem ec95076_3317_1_229 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166 ec95076_3317_1_0 ec95076_3317_1_46 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166 ec95076_3317_1_0 ec95076_3317_1_124 ec95076_3317_1_46 ec95076_3317_1_173

@[reducible] noncomputable def ec95076_3317_1_230 :
    Nat :=
  Nat.add ec95076_3317_1_186 ec95076_3317_1_208

@[reducible] noncomputable def ec95076_3317_1_231 :
    Nat :=
  Nat.add ec95076_3317_1_189 ec95076_3317_1_209

@[reducible] noncomputable def ec95076_3317_1_232 :
    Nat :=
  Nat.add ec95076_3317_1_212 ec95076_3317_1_181

@[reducible] noncomputable def ec95076_3317_1_233 :
    Nat :=
  Nat.add ec95076_3317_1_195 ec95076_3317_1_204

@[reducible] noncomputable def ec95076_3317_1_234 :
    Nat :=
  Nat.add ec95076_3317_1_203 ec95076_3317_1_207

@[reducible] noncomputable def ec95076_3317_1_239 :
    Nat :=
  Nat.add ec95076_3317_1_196 ec95076_3317_1_232

@[reducible] noncomputable def ec95076_3317_1_240 :
    Nat :=
  Nat.add ec95076_3317_1_218 ec95076_3317_1_215

theorem ec95076_3317_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)

theorem ec95076_3317_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)

theorem ec95076_3317_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_43 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)

theorem ec95076_3317_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_43 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)

theorem ec95076_3317_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_3317_1_242 q p l i P)

theorem ec95076_3317_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_3317_1_242 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_250 :
    Nat :=
  Nat.add ec95076_3317_1_233 ec95076_3317_1_234

theorem ec95076_3317_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) ec95076_3317_1_32 (ec95076_3317_1_211 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_221 q p l i P ec95076_3317_1_32 (ec95076_3317_1_92 q p) (ec95076_3317_1_211 q p l i P) (ec95076_3317_1_223 q p l i P)

theorem ec95076_3317_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)

theorem ec95076_3317_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_98 (ec95076_3317_1_251 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)

theorem ec95076_3317_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)

theorem ec95076_3317_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 131152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 131152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 131152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)

theorem ec95076_3317_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_3317_1_256 q p)

theorem ec95076_3317_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_3317_1_256 q p)

@[reducible] noncomputable def ec95076_3317_1_266 :
    Nat :=
  Nat.add ec95076_3317_1_231 ec95076_3317_1_240

theorem ec95076_3317_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (ec95076_3317_1_18 q p) ec95076_3317_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec95076_3317_1_18 q p)) (Nat.mul n ec95076_3317_1_145) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_264 q p (ec95076_3317_1_18 q p) ec95076_3317_1_145

@[reducible] noncomputable def ec95076_3317_1_268 :
    Nat :=
  Nat.add ec95076_3317_1_230 ec95076_3317_1_250

theorem ec95076_3317_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) ec95076_3317_1_20 (ec95076_3317_1_167 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_221 q p l i P ec95076_3317_1_20 (ec95076_3317_1_164 q p) (ec95076_3317_1_167 q p l i P) (ec95076_3317_1_252 q p l i P)

@[reducible] noncomputable def ec95076_3317_1_270 :
    Nat :=
  Nat.add ec95076_3317_1_239 ec95076_3317_1_266

theorem ec95076_3317_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_37 (ec95076_3317_1_235 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_241 q p l i P ec95076_3317_1_37 (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_235 q p l i P) (ec95076_3317_1_243 q p l i P)

theorem ec95076_3317_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3317_1_176 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_43 ec95076_3317_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_245 q p l i P ec95076_3317_1_37 (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_235 q p l i P) (ec95076_3317_1_243 q p l i P)

theorem ec95076_3317_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P)) (ec95076_3317_1_24 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_35 ec95076_3317_1_2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_224 q p l i P ec95076_3317_1_2 (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_142 q p l i P) (ec95076_3317_1_269 q p l i P)

theorem ec95076_3317_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) ec95076_3317_1_2 (ec95076_3317_1_142 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_221 q p l i P ec95076_3317_1_2 (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_142 q p l i P) (ec95076_3317_1_269 q p l i P)

theorem ec95076_3317_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_31 (ec95076_3317_1_228 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_241 q p l i P ec95076_3317_1_31 (ec95076_3317_1_79 q p) (ec95076_3317_1_228 q p l i P) (ec95076_3317_1_271 q p l i P)

theorem ec95076_3317_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_95 (ec95076_3317_1_249 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_95 ec95076_3317_1_133 (ec95076_3317_1_249 q p) (ec95076_3317_1_254 q p)

theorem ec95076_3317_1_277 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3317_1_124 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_3317_1_22 ec95076_3317_1_166 (Nat.add ec95076_3317_1_51 ec95076_3317_1_72) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3317_1_124 (nat_lit 0) (ec95076_3317_1_26 ec95076_3317_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_3317_1_172) (ec95076_3317_1_170 ec95076_3317_1_0 ec95076_3317_1_124 ec95076_3317_1_46 ec95076_3317_1_173) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_3317_1_172 ec95076_3317_1_51 ec95076_3317_1_72 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_3317_1_172 ec95076_3317_1_38 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_3317_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3317_1_25 (nat_lit 0) ec95076_3317_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_3317_1_172) (ec95076_3317_1_171 (nat_lit 1) ec95076_3317_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_3317_1_229) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_3317_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_3317_1_25) ec95076_3317_1_124 ec95076_3317_1_36 ec95076_3317_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_3317_1_172 ec95076_3317_1_25 ec95076_3317_1_33 (nat_lit 10000) (ec95076_3317_1_170 (nat_lit 1) ec95076_3317_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_3317_1_229)) (ec95076_3317_1_171 ec95076_3317_1_0 ec95076_3317_1_124 ec95076_3317_1_46 ec95076_3317_1_173) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_3317_1_124 ec95076_3317_1_25 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_3317_1_105)))

theorem ec95076_3317_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_3317_1_5 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3317_1_124 (ec95076_3317_1_5 q p) ec95076_3317_1_277 (ec95076_3317_1_7 q p)

theorem ec95076_3317_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3317_1_5 q p) ec95076_3317_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_3317_1_58 q p).1 (ec95076_3317_1_278 q p)

theorem ec95076_3317_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_16 (ec95076_3317_1_199 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_241 q p l i P ec95076_3317_1_16 (ec95076_3317_1_179 q p l i P) (ec95076_3317_1_199 q p l i P) (ec95076_3317_1_275 q p l i P)

theorem ec95076_3317_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_1 (ec95076_3317_1_132 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_241 q p l i P ec95076_3317_1_1 (ec95076_3317_1_159 q p) (ec95076_3317_1_132 q p l i P) (ec95076_3317_1_280 q p l i P)

theorem ec95076_3317_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_93 (ec95076_3317_1_248 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_93 (ec95076_3317_1_165 q p) (ec95076_3317_1_248 q p) (ec95076_3317_1_276 q p)

theorem ec95076_3317_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_80 (ec95076_3317_1_237 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_80 (ec95076_3317_1_90 q p) (ec95076_3317_1_237 q p) (ec95076_3317_1_282 q p)

theorem ec95076_3317_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_73 (ec95076_3317_1_236 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_73 (ec95076_3317_1_87 q p) (ec95076_3317_1_236 q p) (ec95076_3317_1_283 q p)

theorem ec95076_3317_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_70 (ec95076_3317_1_219 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_70 (ec95076_3317_1_96 q p) (ec95076_3317_1_219 q p) (ec95076_3317_1_285 q p)

theorem ec95076_3317_1_287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)) (ec95076_3317_1_18 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_98 ec95076_3317_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_257 q p ec95076_3317_1_60 (ec95076_3317_1_18 q p) (ec95076_3317_1_214 q p) (ec95076_3317_1_286 q p)

theorem ec95076_3317_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_60 (ec95076_3317_1_214 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_60 (ec95076_3317_1_18 q p) (ec95076_3317_1_214 q p) (ec95076_3317_1_286 q p)

theorem ec95076_3317_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_56 ec95076_3317_1_200 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_56 (ec95076_3317_1_89 q p) ec95076_3317_1_200 (ec95076_3317_1_288 q p)

theorem ec95076_3317_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_48 ec95076_3317_1_185 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_48 ec95076_3317_1_14 ec95076_3317_1_185 (ec95076_3317_1_289 q p)

theorem ec95076_3317_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_40 ec95076_3317_1_174 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_40 ec95076_3317_1_11 ec95076_3317_1_174 (ec95076_3317_1_290 q p)

theorem ec95076_3317_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_30 ec95076_3317_1_156 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_30 ec95076_3317_1_13 ec95076_3317_1_156 (ec95076_3317_1_291 q p)

theorem ec95076_3317_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_17 ec95076_3317_1_130 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_17 ec95076_3317_1_12 ec95076_3317_1_130 (ec95076_3317_1_292 q p)

theorem ec95076_3317_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)) ec95076_3317_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_98 ec95076_3317_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_257 q p ec95076_3317_1_3 ec95076_3317_1_84 ec95076_3317_1_44 (ec95076_3317_1_293 q p)

theorem ec95076_3317_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_3317_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_98 ec95076_3317_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_253 q p ec95076_3317_1_3 ec95076_3317_1_84 ec95076_3317_1_44 (ec95076_3317_1_293 q p)

theorem ec95076_3317_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) ec95076_3317_1_3 ec95076_3317_1_44 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_255 q p ec95076_3317_1_3 ec95076_3317_1_84 ec95076_3317_1_44 (ec95076_3317_1_293 q p)

theorem ec95076_3317_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_3317_1_198) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_198 Bool.false (nat_lit 63) (ec95076_3317_1_258 q p (ec95076_3317_1_87 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_3317_1_18 q p)) ec95076_3317_1_155 ec95076_3317_1_151 (ec95076_3317_1_253 q p ec95076_3317_1_73 (ec95076_3317_1_87 q p) (ec95076_3317_1_236 q p) (ec95076_3317_1_283 q p)) (ec95076_3317_1_267 q p (nat_lit 3) (ec95076_3317_1_287 q p)) (ec95076_3317_1_59 q p).2.1)

theorem ec95076_3317_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance)))) → @LE.le Real Real.instLE (ec95076_3317_1_146 q p l i P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec95076_3317_1_35 (ec95076_3317_1_216 q p l i P) (Nat.add ec95076_3317_1_112 ec95076_3317_1_187) (ec95076_3317_1_146 q p l i P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Nat.add ec95076_3317_1_47 ec95076_3317_1_54) (nat_lit 0) (ec95076_3317_1_226 q p l i P (ec95076_3317_1_125 q p l i P) (ec95076_3317_1_24 q p l i P) ec95076_3317_1_47 ec95076_3317_1_54 (ec95076_3317_1_224 q p l i P (nat_lit 1) (ec95076_3317_1_125 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec95076_3317_1_274 q p l i P)) (ec95076_3317_1_273 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_3317_1_222 q p l i P)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_3317_1_227 q p l i P ec95076_3317_1_112 ec95076_3317_1_187 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_3317_1_222 q p l i P) ec95076_3317_1_104 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_3317_1_222 q p l i P) (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_164 q p) ec95076_3317_1_55 ec95076_3317_1_62 (ec95076_3317_1_220 q p l i P ec95076_3317_1_2 (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_142 q p l i P) (ec95076_3317_1_269 q p l i P)) (ec95076_3317_1_224 q p l i P ec95076_3317_1_20 (ec95076_3317_1_164 q p) (ec95076_3317_1_167 q p l i P) (ec95076_3317_1_252 q p l i P)) h)) (ec95076_3317_1_227 q p l i P ec95076_3317_1_121 ec95076_3317_1_144 Bool.false Bool.false (ec95076_3317_1_225 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_3317_1_164 q p)) (ec95076_3317_1_92 q p) ec95076_3317_1_68 ec95076_3317_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_3317_1_222 q p l i P) (ec95076_3317_1_164 q p) ec95076_3317_1_64 (nat_lit 2) (ec95076_3317_1_220 q p l i P ec95076_3317_1_20 (ec95076_3317_1_164 q p) (ec95076_3317_1_167 q p l i P) (ec95076_3317_1_252 q p l i P))) (ec95076_3317_1_224 q p l i P ec95076_3317_1_32 (ec95076_3317_1_92 q p) (ec95076_3317_1_211 q p l i P) (ec95076_3317_1_223 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_3317_1_164 q p) (ec95076_3317_1_92 q p) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec95076_3317_1_92 q p) ec95076_3317_1_86 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec95076_3317_1_76 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))) (ec95076_3317_1_225 q p l i P (ec95076_3317_1_125 q p l i P) (ec95076_3317_1_110 q p l i P) ec95076_3317_1_45 ec95076_3317_1_107 (ec95076_3317_1_220 q p l i P (nat_lit 1) (ec95076_3317_1_125 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec95076_3317_1_274 q p l i P)) (ec95076_3317_1_226 q p l i P (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_94 q p) ec95076_3317_1_54 ec95076_3317_1_67 (ec95076_3317_1_273 q p l i P) (ec95076_3317_1_220 q p l i P ec95076_3317_1_32 (ec95076_3317_1_92 q p) (ec95076_3317_1_211 q p l i P) (ec95076_3317_1_223 q p l i P))) (ec95076_3317_1_106 q p l i P))))

theorem ec95076_3317_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_118 ec95076_3317_1_178) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_118 ec95076_3317_1_178 Bool.true Bool.false (ec95076_3317_1_261 q p ec95076_3317_1_109 Bool.true (nat_lit 10985) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_3317_1_256 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3317_1_25 (nat_lit 0) ec95076_3317_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_3317_1_256 q p)) (ec95076_3317_1_257 q p (nat_lit 1) ec95076_3317_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131152)) (ec95076_3317_1_296 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec95076_3317_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3317_1_165 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3317_1_90 q p) (ec95076_3317_1_96 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_202 ec95076_3317_1_162) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_262 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3317_1_90 q p) (ec95076_3317_1_96 q p)) (ec95076_3317_1_165 q p) ec95076_3317_1_202 ec95076_3317_1_162 (ec95076_3317_1_259 q p (ec95076_3317_1_90 q p) (ec95076_3317_1_96 q p) ec95076_3317_1_157 ec95076_3317_1_152 (ec95076_3317_1_253 q p ec95076_3317_1_80 (ec95076_3317_1_90 q p) (ec95076_3317_1_237 q p) (ec95076_3317_1_282 q p)) (ec95076_3317_1_253 q p ec95076_3317_1_70 (ec95076_3317_1_96 q p) (ec95076_3317_1_219 q p) (ec95076_3317_1_285 q p))) (ec95076_3317_1_257 q p ec95076_3317_1_93 (ec95076_3317_1_165 q p) (ec95076_3317_1_248 q p) (ec95076_3317_1_276 q p))

theorem ec95076_3317_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_203 ec95076_3317_1_207) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_203 ec95076_3317_1_207 Bool.false Bool.false (ec95076_3317_1_298 q p)

theorem ec95076_3317_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3317_1_89 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_3317_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_139 ec95076_3317_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_258 q p (ec95076_3317_1_89 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_3317_1_18 q p)) ec95076_3317_1_139 ec95076_3317_1_153 (ec95076_3317_1_253 q p ec95076_3317_1_56 (ec95076_3317_1_89 q p) ec95076_3317_1_200 (ec95076_3317_1_288 q p)) (ec95076_3317_1_267 q p (nat_lit 4) (ec95076_3317_1_287 q p))

theorem ec95076_3317_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_139 ec95076_3317_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_304 q p (ec95076_3317_1_23 q p ec95076_3317_1_19 (@Eq.refl Bool Bool.true)).2.2.1

theorem ec95076_3317_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_3317_1_192) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_192 Bool.false (nat_lit 63) (ec95076_3317_1_305 q p)

theorem ec95076_3317_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance)))) → @LE.le Real Real.instLE (ec95076_3317_1_205 q p l i P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec95076_3317_1_77 q p) (ec95076_3317_1_146 q p l i P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_3317_1_205 q p l i P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_3317_1_81 q p (ec95076_3317_1_125 q p l i P) (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_117 q p l i P) (ec95076_3317_1_177 q p l i P) (ec95076_3317_1_119 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.zero (ec95076_3317_1_77 q p)) (ec95076_3317_1_279 q p) (ec95076_3317_1_299 q p l i P h)

theorem ec95076_3317_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_195 ec95076_3317_1_204) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_195 ec95076_3317_1_204 Bool.false Bool.false (ec95076_3317_1_306 q p)

theorem ec95076_3317_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3317_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_3317_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_140 ec95076_3317_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_262 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_3317_1_14) ec95076_3317_1_11 ec95076_3317_1_140 ec95076_3317_1_129 (ec95076_3317_1_263 q p ec95076_3317_1_14 ec95076_3317_1_135 (nat_lit 4) (ec95076_3317_1_253 q p ec95076_3317_1_48 ec95076_3317_1_14 ec95076_3317_1_185 (ec95076_3317_1_289 q p))) (ec95076_3317_1_257 q p ec95076_3317_1_40 ec95076_3317_1_11 ec95076_3317_1_174 (ec95076_3317_1_290 q p))

theorem ec95076_3317_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_140 ec95076_3317_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_309 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

theorem ec95076_3317_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 831)) ec95076_3317_1_188) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_188 Bool.false (nat_lit 831) (ec95076_3317_1_310 q p)

theorem ec95076_3317_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3317_1_89 q p) ec95076_3317_1_91) (Nat.add ec95076_3317_1_138 ec95076_3317_1_114) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_3317_1_256 q p) (ec95076_3317_1_89 q p) ec95076_3317_1_91 ec95076_3317_1_138 ec95076_3317_1_114 (ec95076_3317_1_257 q p ec95076_3317_1_56 (ec95076_3317_1_89 q p) ec95076_3317_1_200 (ec95076_3317_1_288 q p)) (ec95076_3317_1_264 q p ec95076_3317_1_84 ec95076_3317_1_111 (nat_lit 1) (ec95076_3317_1_294 q p))

theorem ec95076_3317_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_3317_1_27 ec95076_3317_1_11)) (Nat.add ec95076_3317_1_127 ec95076_3317_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_259 q p ec95076_3317_1_27 ec95076_3317_1_11 ec95076_3317_1_127 ec95076_3317_1_128 (ec95076_3317_1_263 q p ec95076_3317_1_13 ec95076_3317_1_120 (nat_lit 4) (ec95076_3317_1_253 q p ec95076_3317_1_30 ec95076_3317_1_13 ec95076_3317_1_156 (ec95076_3317_1_291 q p))) (ec95076_3317_1_253 q p ec95076_3317_1_40 ec95076_3317_1_11 ec95076_3317_1_174 (ec95076_3317_1_290 q p))

theorem ec95076_3317_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_189 ec95076_3317_1_209) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_189 ec95076_3317_1_209 Bool.false Bool.false (ec95076_3317_1_312 q p)

theorem ec95076_3317_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3317_1_256 q p) ec95076_3317_1_12 ec95076_3317_1_115 → @Eq Real ec95076_3317_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_3317_1_27 ec95076_3317_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_183 ec95076_3317_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_262 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_3317_1_27 ec95076_3317_1_11) ec95076_3317_1_12 ec95076_3317_1_183 ec95076_3317_1_115 (ec95076_3317_1_314 q p)

theorem ec95076_3317_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_3317_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_3317_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_116 ec95076_3317_1_141) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_265 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_3317_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_3317_1_14) ec95076_3317_1_116 ec95076_3317_1_141 (ec95076_3317_1_263 q p ec95076_3317_1_84 ec95076_3317_1_108 (nat_lit 594) (ec95076_3317_1_295 q p)) (ec95076_3317_1_264 q p ec95076_3317_1_14 ec95076_3317_1_134 (nat_lit 256) (ec95076_3317_1_257 q p ec95076_3317_1_48 ec95076_3317_1_14 ec95076_3317_1_185 (ec95076_3317_1_289 q p)))

theorem ec95076_3317_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3317_1_13 ec95076_3317_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_108 ec95076_3317_1_123) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_262 q p ec95076_3317_1_84 ec95076_3317_1_13 ec95076_3317_1_108 ec95076_3317_1_123 (ec95076_3317_1_295 q p) (ec95076_3317_1_257 q p ec95076_3317_1_30 ec95076_3317_1_13 ec95076_3317_1_156 (ec95076_3317_1_291 q p))

theorem ec95076_3317_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_108 ec95076_3317_1_123) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_321 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec95076_3317_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 3327)) ec95076_3317_1_180) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_180 Bool.false (nat_lit 3327) (ec95076_3317_1_322 q p)

theorem ec95076_3317_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) (Nat.add ec95076_3317_1_122 (nat_lit 0)) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_3317_1_242 q p l i P) (ec95076_3317_1_205 q p l i P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3317_1_122 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_3317_1_242 q p l i P) (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_117 q p l i P) ec95076_3317_1_82 ec95076_3317_1_57 (ec95076_3317_1_272 q p l i P) (ec95076_3317_1_245 q p l i P (nat_lit 1) (ec95076_3317_1_117 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec95076_3317_1_281 q p l i P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_3317_1_242 q p l i P)) (ec95076_3317_1_307 q p l i P h)

theorem ec95076_3317_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3317_1_84 ec95076_3317_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_103 ec95076_3317_1_111) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_262 q p ec95076_3317_1_25 ec95076_3317_1_84 ec95076_3317_1_103 ec95076_3317_1_111 (ec95076_3317_1_253 q p (nat_lit 1) ec95076_3317_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 131152)) (ec95076_3317_1_296 q p)) (ec95076_3317_1_294 q p)

theorem ec95076_3317_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_103 ec95076_3317_1_111) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_327 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_3317_1_84 ec95076_3317_1_25 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec95076_3317_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_3317_1_165 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3317_1_89 q p) ec95076_3317_1_91) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_161 ec95076_3317_1_184) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_265 q p (ec95076_3317_1_165 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3317_1_89 q p) ec95076_3317_1_91) ec95076_3317_1_161 ec95076_3317_1_184 (ec95076_3317_1_253 q p ec95076_3317_1_93 (ec95076_3317_1_165 q p) (ec95076_3317_1_248 q p) (ec95076_3317_1_276 q p)) (ec95076_3317_1_313 q p)

theorem ec95076_3317_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 10985)) ec95076_3317_1_175) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_175 Bool.false (nat_lit 10985) (ec95076_3317_1_328 q p)

theorem ec95076_3317_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_203 ec95076_3317_1_207) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_302 q p (ec95076_3317_1_261 q p ec95076_3317_1_201 Bool.false (nat_lit 63) (ec95076_3317_1_262 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec95076_3317_1_18 q p)) (ec95076_3317_1_90 q p) ec95076_3317_1_148 ec95076_3317_1_158 (ec95076_3317_1_263 q p (ec95076_3317_1_18 q p) ec95076_3317_1_147 (nat_lit 20) (ec95076_3317_1_253 q p ec95076_3317_1_60 (ec95076_3317_1_18 q p) (ec95076_3317_1_214 q p) (ec95076_3317_1_286 q p))) (ec95076_3317_1_257 q p ec95076_3317_1_80 (ec95076_3317_1_90 q p) (ec95076_3317_1_237 q p) (ec95076_3317_1_282 q p)) (ec95076_3317_1_58 q p).2.1))

theorem ec95076_3317_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_195 ec95076_3317_1_204) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_308 q p (ec95076_3317_1_261 q p ec95076_3317_1_197 Bool.false (nat_lit 63) (ec95076_3317_1_262 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3317_1_87 q p)) (ec95076_3317_1_96 q p) ec95076_3317_1_154 ec95076_3317_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_3317_1_256 q p) (ec95076_3317_1_87 q p) ec95076_3317_1_154 (ec95076_3317_1_257 q p ec95076_3317_1_73 (ec95076_3317_1_87 q p) (ec95076_3317_1_236 q p) (ec95076_3317_1_283 q p))) (ec95076_3317_1_257 q p ec95076_3317_1_70 (ec95076_3317_1_96 q p) (ec95076_3317_1_219 q p) (ec95076_3317_1_285 q p)) (ec95076_3317_1_85 q p).1))

theorem ec95076_3317_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3317_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_3317_1_27 ec95076_3317_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_183 ec95076_3317_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_317 q p (ec95076_3317_1_257 q p ec95076_3317_1_17 ec95076_3317_1_12 ec95076_3317_1_130 (ec95076_3317_1_292 q p))

theorem ec95076_3317_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_233 ec95076_3317_1_234) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_233 ec95076_3317_1_234 Bool.false Bool.false (ec95076_3317_1_332 q p)

theorem ec95076_3317_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_189 ec95076_3317_1_209) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_316 q p (ec95076_3317_1_261 q p ec95076_3317_1_206 Bool.false (nat_lit 831) (ec95076_3317_1_265 q p ec95076_3317_1_133 (ec95076_3317_1_18 q p) ec95076_3317_1_168 ec95076_3317_1_145 (ec95076_3317_1_253 q p ec95076_3317_1_95 ec95076_3317_1_133 (ec95076_3317_1_249 q p) (ec95076_3317_1_254 q p)) (ec95076_3317_1_287 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_3317_1_124 (ec95076_3317_1_5 q p) (ec95076_3317_1_7 q p) ec95076_3317_1_277)))

theorem ec95076_3317_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) (Nat.add ec95076_3317_1_160 ec95076_3317_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance))))) ↦ ec95076_3317_1_246 q p l i P ec95076_3317_1_160 ec95076_3317_1_126 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_3317_1_242 q p l i P) (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_191 q p l i P) ec95076_3317_1_82 ec95076_3317_1_102 (ec95076_3317_1_272 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_3317_1_242 q p l i P) (ec95076_3317_1_117 q p l i P) (ec95076_3317_1_163 q p) ec95076_3317_1_53 ec95076_3317_1_61 (ec95076_3317_1_244 q p l i P (nat_lit 1) (ec95076_3317_1_117 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec95076_3317_1_281 q p l i P)) (ec95076_3317_1_245 q p l i P ec95076_3317_1_1 (ec95076_3317_1_159 q p) (ec95076_3317_1_132 q p l i P) (ec95076_3317_1_280 q p l i P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec95076_3317_1_77 q p) (ec95076_3317_1_125 q p l i P) (ec95076_3317_1_110 q p l i P) (ec95076_3317_1_176 q p l i P) (ec95076_3317_1_191 q p l i P) (ec95076_3317_1_177 q p l i P) (ec95076_3317_1_81 q p (ec95076_3317_1_24 q p l i P) (ec95076_3317_1_94 q p) (ec95076_3317_1_117 q p l i P) (ec95076_3317_1_163 q p) (ec95076_3317_1_119 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.neg (ec95076_3317_1_77 q p) (ec95076_3317_1_92 q p) (ec95076_3317_1_159 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec95076_3317_1_159 q p)))) (ec95076_3317_1_106 q p l i P))) (ec95076_3317_1_325 q p l i P h)

theorem ec95076_3317_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_240 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_231 ec95076_3317_1_240) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_231 ec95076_3317_1_240 Bool.false Bool.false (ec95076_3317_1_337 q p)

theorem ec95076_3317_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_118 ec95076_3317_1_178) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_300 q p (ec95076_3317_1_330 q p)

theorem ec95076_3317_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_233 ec95076_3317_1_234) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_335 q p (ec95076_3317_1_331 q p)

theorem ec95076_3317_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_37 (ec95076_3317_1_235 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_271 q p l i P

theorem ec95076_3317_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) ec95076_3317_1_31 (ec95076_3317_1_228 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_275 q p l i P

theorem ec95076_3317_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3317_1_43 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_244 q p l i P

theorem ec95076_3317_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_247 q p l i P

theorem ec95076_3317_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_242 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_246 q p l i P

theorem ec95076_3317_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3317_1_43 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_3317_1_245 q p l i P

theorem ec95076_5935_1_51 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0)

@[reducible] noncomputable def ec95076_5935_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_64

@[reducible] noncomputable def ec95076_5935_1_126 :
    Nat :=
  ec95076_5935_1_94 (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_200 :
    Nat :=
  ec95076_5935_1_94 ec95076_5935_1_7

@[reducible] noncomputable def ec95076_5935_1_205 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_5935_1_126

@[reducible] noncomputable def ec95076_5935_1_273 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec95076_5935_1_205

@[reducible] noncomputable def ec95076_5935_1_540 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531

@[reducible] noncomputable def ec95076_5935_1_542 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531

@[reducible] noncomputable def ec95076_5935_1_546 :
    Nat :=
  ec95076_5935_1_540 (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_548 :
    Nat :=
  ec95076_5935_1_542 (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_559 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_20

@[reducible] noncomputable def ec95076_5935_1_560 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_20

@[reducible] noncomputable def ec95076_5935_1_564 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec95076_5935_1_546

@[reducible] noncomputable def ec95076_5935_1_574 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_5935_1_546

@[reducible] noncomputable def ec95076_5935_1_588 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_57

@[reducible] noncomputable def ec95076_5935_1_589 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_57

@[reducible] noncomputable def ec95076_5935_1_597 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593

@[reducible] noncomputable def ec95076_5935_1_600 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593

@[reducible] noncomputable def ec95076_5935_1_602 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 126804984798015713278164990)) ec95076_5935_1_574

@[reducible] noncomputable def ec95076_5935_1_607 :
    Nat :=
  Nat.mul (nat_lit 20) ec95076_5935_1_589

@[reducible] noncomputable def ec95076_5935_1_609 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_118

@[reducible] noncomputable def ec95076_5935_1_610 :
    Nat :=
  ec95076_5935_1_597 (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_613 :
    Nat :=
  ec95076_5935_1_600 (nat_lit 1)

@[reducible] noncomputable def ec95076_5935_1_615 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_118

@[reducible] noncomputable def ec95076_5935_1_619 :
    Nat :=
  Nat.mul (nat_lit 3) ec95076_5935_1_588

@[reducible] noncomputable def ec95076_5935_1_627 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_196

@[reducible] noncomputable def ec95076_5935_1_630 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_5935_1_615

@[reducible] noncomputable def ec95076_5935_1_632 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_196

@[reducible] noncomputable def ec95076_5935_1_633 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_31

@[reducible] noncomputable def ec95076_5935_1_635 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec95076_5935_1_610

@[reducible] noncomputable def ec95076_5935_1_636 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_5935_1_610

@[reducible] noncomputable def ec95076_5935_1_637 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_31

@[reducible] noncomputable def ec95076_5935_1_647 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_234

@[reducible] noncomputable def ec95076_5935_1_651 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_55

@[reducible] noncomputable def ec95076_5935_1_654 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_234

@[reducible] noncomputable def ec95076_5935_1_658 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_55

@[reducible] noncomputable def ec95076_5935_1_665 :
    Nat :=
  ec95076_5935_1_37 ec95076_5935_1_636

@[reducible] noncomputable def ec95076_5935_1_670 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_117

@[reducible] noncomputable def ec95076_5935_1_671 :
    Nat :=
  Nat.mul (nat_lit 20) ec95076_5935_1_658

@[reducible] noncomputable def ec95076_5935_1_672 :
    Nat :=
  Nat.mul (nat_lit 3) ec95076_5935_1_651

@[reducible] noncomputable def ec95076_5935_1_673 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_307

@[reducible] noncomputable def ec95076_5935_1_680 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_117

theorem ec95076_5935_1_682 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_64 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q)

@[reducible] noncomputable def ec95076_5935_1_683 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_307

theorem ec95076_5935_1_685 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_64 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q)

theorem ec95076_5935_1_686 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q) ec95076_5935_1_64 (ec95076_5935_1_599 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q)

@[reducible] noncomputable def ec95076_5935_1_695 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_195

@[reducible] noncomputable def ec95076_5935_1_699 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_195

theorem ec95076_5935_1_702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_138 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_704 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_333

@[reducible] noncomputable def ec95076_5935_1_707 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_333

theorem ec95076_5935_1_711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_138 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_717 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_5935_1_680

@[reducible] noncomputable def ec95076_5935_1_718 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_5935_1_670

theorem ec95076_5935_1_720 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_703 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_703 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_5935_1_703 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_724 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_233

@[reducible] noncomputable def ec95076_5935_1_733 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_353

@[reducible] noncomputable def ec95076_5935_1_742 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_353

@[reducible] noncomputable def ec95076_5935_1_744 :
    Nat :=
  Nat.mul (nat_lit 65536) ec95076_5935_1_707

@[reducible] noncomputable def ec95076_5935_1_756 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_366

@[reducible] noncomputable def ec95076_5935_1_757 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_300

@[reducible] noncomputable def ec95076_5935_1_760 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_300

@[reducible] noncomputable def ec95076_5935_1_768 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_366

@[reducible] noncomputable def ec95076_5935_1_771 :
    Nat → Nat :=
  Nat.add ec95076_5935_1_768

@[reducible] noncomputable def ec95076_5935_1_774 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_378

@[reducible] noncomputable def ec95076_5935_1_775 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_320

@[reducible] noncomputable def ec95076_5935_1_783 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_378

@[reducible] noncomputable def ec95076_5935_1_788 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_5935_1_756

@[reducible] noncomputable def ec95076_5935_1_789 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_320

@[reducible] noncomputable def ec95076_5935_1_793 :
    Nat → Nat :=
  Nat.add ec95076_5935_1_775

@[reducible] noncomputable def ec95076_5935_1_800 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_407

@[reducible] noncomputable def ec95076_5935_1_803 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_407

@[reducible] noncomputable def ec95076_5935_1_807 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_351

@[reducible] noncomputable def ec95076_5935_1_808 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_351

@[reducible] noncomputable def ec95076_5935_1_814 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_434

@[reducible] noncomputable def ec95076_5935_1_816 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_358

@[reducible] noncomputable def ec95076_5935_1_818 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_434

@[reducible] noncomputable def ec95076_5935_1_820 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_358

@[reducible] noncomputable def ec95076_5935_1_824 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_439

@[reducible] noncomputable def ec95076_5935_1_827 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_439

@[reducible] noncomputable def ec95076_5935_1_830 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_5935_1_818

@[reducible] noncomputable def ec95076_5935_1_835 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_377

@[reducible] noncomputable def ec95076_5935_1_837 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_377

@[reducible] noncomputable def ec95076_5935_1_839 :
    Nat → Nat :=
  Nat.add ec95076_5935_1_835

@[reducible] noncomputable def ec95076_5935_1_843 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_468

@[reducible] noncomputable def ec95076_5935_1_845 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_468

@[reducible] noncomputable def ec95076_5935_1_846 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_411

@[reducible] noncomputable def ec95076_5935_1_847 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_411

@[reducible] noncomputable def ec95076_5935_1_848 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_5935_1_837

@[reducible] noncomputable def ec95076_5935_1_851 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_486

@[reducible] noncomputable def ec95076_5935_1_856 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_5935_1_843

@[reducible] noncomputable def ec95076_5935_1_859 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_486

@[reducible] noncomputable def ec95076_5935_1_861 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_5935_1_845

@[reducible] noncomputable def ec95076_5935_1_862 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_424

@[reducible] noncomputable def ec95076_5935_1_863 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_424

theorem ec95076_5935_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)

@[reducible] noncomputable def ec95076_5935_1_870 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_504

@[reducible] noncomputable def ec95076_5935_1_871 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_504

@[reducible] noncomputable def ec95076_5935_1_872 :
    Nat :=
  Nat.mul (nat_lit 65536) ec95076_5935_1_862

@[reducible] noncomputable def ec95076_5935_1_874 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_445

@[reducible] noncomputable def ec95076_5935_1_875 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_445

@[reducible] noncomputable def ec95076_5935_1_878 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_460

@[reducible] noncomputable def ec95076_5935_1_883 :
    Nat :=
  ec95076_5935_1_542 ec95076_5935_1_512

@[reducible] noncomputable def ec95076_5935_1_885 :
    Nat :=
  ec95076_5935_1_540 ec95076_5935_1_512

@[reducible] noncomputable def ec95076_5935_1_886 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_460

@[reducible] noncomputable def ec95076_5935_1_887 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_5935_1_870

@[reducible] noncomputable def ec95076_5935_1_894 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_485

@[reducible] noncomputable def ec95076_5935_1_897 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_485

@[reducible] noncomputable def ec95076_5935_1_912 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_5935_1_894

@[reducible] noncomputable def ec95076_5935_1_913 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_502

@[reducible] noncomputable def ec95076_5935_1_916 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_502

@[reducible] noncomputable def ec95076_5935_1_920 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_520

@[reducible] noncomputable def ec95076_5935_1_926 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_520

@[reducible] noncomputable def ec95076_5935_1_936 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_527

@[reducible] noncomputable def ec95076_5935_1_937 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_5935_1_926

@[reducible] noncomputable def ec95076_5935_1_938 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_5935_1_920

@[reducible] noncomputable def ec95076_5935_1_939 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_527

@[reducible] noncomputable def ec95076_5935_1_944 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_547

@[reducible] noncomputable def ec95076_5935_1_948 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_547

@[reducible] noncomputable def ec95076_5935_1_950 :
    Nat :=
  ec95076_5935_1_600 ec95076_5935_1_561

@[reducible] noncomputable def ec95076_5935_1_951 :
    Nat :=
  Nat.add ec95076_5935_1_548 ec95076_5935_1_609

@[reducible] noncomputable def ec95076_5935_1_954 :
    Nat :=
  ec95076_5935_1_597 ec95076_5935_1_561

@[reducible] noncomputable def ec95076_5935_1_958 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_5935_1_948

@[reducible] noncomputable def ec95076_5935_1_968 :
    Nat :=
  Nat.add ec95076_5935_1_559 ec95076_5935_1_619

@[reducible] noncomputable def ec95076_5935_1_970 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 136476391354932746675814399)) ec95076_5935_1_951

@[reducible] noncomputable def ec95076_5935_1_977 :
    Nat :=
  ec95076_5935_1_18 ec95076_5935_1_968

@[reducible] noncomputable def ec95076_5935_1_979 :
    Nat :=
  Nat.add ec95076_5935_1_647 ec95076_5935_1_564

@[reducible] noncomputable def ec95076_5935_1_989 :
    Nat :=
  Nat.add ec95076_5935_1_627 ec95076_5935_1_654

@[reducible] noncomputable def ec95076_5935_1_990 :
    Nat :=
  Nat.add ec95076_5935_1_613 ec95076_5935_1_670

@[reducible] noncomputable def ec95076_5935_1_999 :
    Nat :=
  Nat.add ec95076_5935_1_633 ec95076_5935_1_672

@[reducible] noncomputable def ec95076_5935_1_1000 :
    Nat :=
  Nat.add ec95076_5935_1_733 ec95076_5935_1_588

@[reducible] noncomputable def ec95076_5935_1_1004 :
    Nat :=
  ec95076_5935_1_16 ec95076_5935_1_990

@[reducible] noncomputable def ec95076_5935_1_1008 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_999

@[reducible] noncomputable def ec95076_5935_1_1011 :
    Nat :=
  ec95076_5935_1_19 ec95076_5935_1_1000

@[reducible] noncomputable def ec95076_5935_1_1018 :
    Nat :=
  ec95076_5935_1_793 ec95076_5935_1_635

@[reducible] noncomputable def ec95076_5935_1_1022 :
    Nat :=
  Nat.add ec95076_5935_1_632 ec95076_5935_1_788

@[reducible] noncomputable def ec95076_5935_1_1026 :
    Nat :=
  Nat.add ec95076_5935_1_615 ec95076_5935_1_814

@[reducible] noncomputable def ec95076_5935_1_1028 :
    Nat :=
  Nat.add ec95076_5935_1_695 ec95076_5935_1_724

@[reducible] noncomputable def ec95076_5935_1_1032 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13835058055282163711)) ec95076_5935_1_1022

@[reducible] noncomputable def ec95076_5935_1_1036 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41103477866897391940009983)) ec95076_5935_1_1026

@[reducible] noncomputable def ec95076_5935_1_1040 :
    Nat :=
  Nat.add ec95076_5935_1_816 ec95076_5935_1_651

@[reducible] noncomputable def ec95076_5935_1_1041 :
    Nat :=
  Nat.add ec95076_5935_1_887 ec95076_5935_1_546

@[reducible] noncomputable def ec95076_5935_1_1046 :
    Nat :=
  Nat.add ec95076_5935_1_560 ec95076_5935_1_885

@[reducible] noncomputable def ec95076_5935_1_1048 :
    Nat :=
  Nat.add ec95076_5935_1_607 ec95076_5935_1_859

@[reducible] noncomputable def ec95076_5935_1_1049 :
    Nat :=
  ec95076_5935_1_14 ec95076_5935_1_1040

@[reducible] noncomputable def ec95076_5935_1_1052 :
    Nat :=
  Nat.add ec95076_5935_1_630 ec95076_5935_1_856

@[reducible] noncomputable def ec95076_5935_1_1053 :
    Nat :=
  ec95076_5935_1_771 ec95076_5935_1_774

@[reducible] noncomputable def ec95076_5935_1_1056 :
    Nat :=
  Nat.add ec95076_5935_1_800 ec95076_5935_1_742

@[reducible] noncomputable def ec95076_5935_1_1057 :
    Nat :=
  ec95076_5935_1_18 ec95076_5935_1_1048

@[reducible] noncomputable def ec95076_5935_1_1059 :
    Nat :=
  ec95076_5935_1_18 ec95076_5935_1_1046

@[reducible] noncomputable def ec95076_5935_1_1062 :
    Nat :=
  ec95076_5935_1_19 ec95076_5935_1_1056

@[reducible] noncomputable def ec95076_5935_1_1063 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 160560460417567937265663)) ec95076_5935_1_1052

@[reducible] noncomputable def ec95076_5935_1_1065 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1053

@[reducible] noncomputable def ec95076_5935_1_1066 :
    Nat :=
  Nat.add ec95076_5935_1_699 ec95076_5935_1_848

@[reducible] noncomputable def ec95076_5935_1_1068 :
    Nat :=
  Nat.add ec95076_5935_1_673 ec95076_5935_1_871

@[reducible] noncomputable def ec95076_5935_1_1070 :
    Nat :=
  Nat.add ec95076_5935_1_863 ec95076_5935_1_718

@[reducible] noncomputable def ec95076_5935_1_1072 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1066

@[reducible] noncomputable def ec95076_5935_1_1081 :
    Nat :=
  Nat.add ec95076_5935_1_680 ec95076_5935_1_897

@[reducible] noncomputable def ec95076_5935_1_1085 :
    Nat :=
  Nat.add ec95076_5935_1_875 ec95076_5935_1_760

@[reducible] noncomputable def ec95076_5935_1_1086 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 83415881553409413054726143)) ec95076_5935_1_1081

@[reducible] noncomputable def ec95076_5935_1_1093 :
    Nat :=
  Nat.add ec95076_5935_1_958 ec95076_5935_1_610

@[reducible] noncomputable def ec95076_5935_1_1094 :
    Nat :=
  Nat.add ec95076_5935_1_830 ec95076_5935_1_827

@[reducible] noncomputable def ec95076_5935_1_1095 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_1085

@[reducible] noncomputable def ec95076_5935_1_1096 :
    Nat :=
  Nat.add ec95076_5935_1_637 ec95076_5935_1_954

@[reducible] noncomputable def ec95076_5935_1_1098 :
    Nat :=
  Nat.add ec95076_5935_1_671 ec95076_5935_1_939

@[reducible] noncomputable def ec95076_5935_1_1099 :
    Nat :=
  ec95076_5935_1_839 ec95076_5935_1_847

@[reducible] noncomputable def ec95076_5935_1_1102 :
    Nat :=
  Nat.add ec95076_5935_1_717 ec95076_5935_1_938

@[reducible] noncomputable def ec95076_5935_1_1103 :
    Nat :=
  Nat.add ec95076_5935_1_861 ec95076_5935_1_824

@[reducible] noncomputable def ec95076_5935_1_1106 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1099

@[reducible] noncomputable def ec95076_5935_1_1107 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_1096

@[reducible] noncomputable def ec95076_5935_1_1108 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_1098

@[reducible] noncomputable def ec95076_5935_1_1110 :
    Nat :=
  Nat.add ec95076_5935_1_878 ec95076_5935_1_820

@[reducible] noncomputable def ec95076_5935_1_1114 :
    Nat :=
  ec95076_5935_1_13 ec95076_5935_1_1102

@[reducible] noncomputable def ec95076_5935_1_1115 :
    Nat :=
  ec95076_5935_1_19 ec95076_5935_1_1103

@[reducible] noncomputable def ec95076_5935_1_1117 :
    Nat :=
  Nat.add ec95076_5935_1_936 ec95076_5935_1_757

@[reducible] noncomputable def ec95076_5935_1_1118 :
    Nat :=
  ec95076_5935_1_14 ec95076_5935_1_1110

@[reducible] noncomputable def ec95076_5935_1_1122 :
    Nat :=
  ec95076_5935_1_793 ec95076_5935_1_944

@[reducible] noncomputable def ec95076_5935_1_1123 :
    Nat :=
  Nat.add ec95076_5935_1_851 ec95076_5935_1_883

theorem ec95076_5935_1_1126 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q) ec95076_5935_1_7 (ec95076_5935_1_189 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec95076_5935_1_64 (ec95076_5935_1_599 q) ec95076_5935_1_7 (ec95076_5935_1_479 q) (ec95076_5935_1_189 q) (ec95076_5935_1_686 q)

@[reducible] noncomputable def ec95076_5935_1_1127 :
    Nat :=
  Nat.add ec95076_5935_1_744 ec95076_5935_1_979

@[reducible] noncomputable def ec95076_5935_1_1130 :
    Nat :=
  ec95076_5935_1_27 ec95076_5935_1_1127

@[reducible] noncomputable def ec95076_5935_1_1144 :
    Nat :=
  ec95076_5935_1_771 ec95076_5935_1_989

@[reducible] noncomputable def ec95076_5935_1_1145 :
    Nat :=
  Nat.add ec95076_5935_1_912 ec95076_5935_1_916

@[reducible] noncomputable def ec95076_5935_1_1149 :
    Nat :=
  ec95076_5935_1_27 ec95076_5935_1_1144

@[reducible] noncomputable def ec95076_5935_1_1152 :
    Nat :=
  Nat.add ec95076_5935_1_937 ec95076_5935_1_913

@[reducible] noncomputable def ec95076_5935_1_1154 :
    Nat :=
  Nat.add ec95076_5935_1_950 ec95076_5935_1_894

@[reducible] noncomputable def ec95076_5935_1_1157 :
    Nat :=
  ec95076_5935_1_14 ec95076_5935_1_1152

@[reducible] noncomputable def ec95076_5935_1_1162 :
    Nat :=
  Nat.add ec95076_5935_1_1065 ec95076_5935_1_602

@[reducible] noncomputable def ec95076_5935_1_1173 :
    Nat :=
  ec95076_5935_1_839 ec95076_5935_1_1028

@[reducible] noncomputable def ec95076_5935_1_1175 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1173

@[reducible] noncomputable def ec95076_5935_1_1177 :
    Nat :=
  Nat.add ec95076_5935_1_872 ec95076_5935_1_1018

@[reducible] noncomputable def ec95076_5935_1_1179 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1177

@[reducible] noncomputable def ec95076_5935_1_1181 :
    Nat :=
  Nat.add ec95076_5935_1_1093 ec95076_5935_1_665

@[reducible] noncomputable def ec95076_5935_1_1182 :
    Nat :=
  Nat.add ec95076_5935_1_783 ec95076_5935_1_1068

@[reducible] noncomputable def ec95076_5935_1_1184 :
    Nat :=
  Nat.add ec95076_5935_1_807 ec95076_5935_1_1070

@[reducible] noncomputable def ec95076_5935_1_1186 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1182

@[reducible] noncomputable def ec95076_5935_1_1190 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_1184

@[reducible] noncomputable def ec95076_5935_1_1193 :
    Nat :=
  Nat.add ec95076_5935_1_1094 ec95076_5935_1_803

@[reducible] noncomputable def ec95076_5935_1_1197 :
    Nat :=
  ec95076_5935_1_19 ec95076_5935_1_1193

@[reducible] noncomputable def ec95076_5935_1_1198 :
    Nat :=
  Nat.add ec95076_5935_1_1123 ec95076_5935_1_704

@[reducible] noncomputable def ec95076_5935_1_1201 :
    Nat :=
  ec95076_5935_1_18 ec95076_5935_1_1198

@[reducible] noncomputable def ec95076_5935_1_1202 :
    Nat :=
  Nat.add ec95076_5935_1_1117 ec95076_5935_1_808

@[reducible] noncomputable def ec95076_5935_1_1204 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_1202

@[reducible] noncomputable def ec95076_5935_1_1209 :
    Nat :=
  Nat.add ec95076_5935_1_846 ec95076_5935_1_1122

@[reducible] noncomputable def ec95076_5935_1_1211 :
    Nat :=
  ec95076_5935_1_17 ec95076_5935_1_1209

@[reducible] noncomputable def ec95076_5935_1_1215 :
    Nat :=
  Nat.add ec95076_5935_1_1041 ec95076_5935_1_1032

@[reducible] noncomputable def ec95076_5935_1_1221 :
    Nat :=
  Nat.add ec95076_5935_1_1145 ec95076_5935_1_886

@[reducible] noncomputable def ec95076_5935_1_1225 :
    Nat :=
  ec95076_5935_1_14 ec95076_5935_1_1221

@[reducible] noncomputable def ec95076_5935_1_1226 :
    Nat :=
  Nat.add ec95076_5935_1_1154 ec95076_5935_1_874

@[reducible] noncomputable def ec95076_5935_1_1230 :
    Nat :=
  ec95076_5935_1_15 ec95076_5935_1_1226

@[reducible] noncomputable def ec95076_5935_1_1232 :
    Nat :=
  Nat.add ec95076_5935_1_1059 ec95076_5935_1_1057

@[reducible] noncomputable def ec95076_5935_1_1241 :
    Nat :=
  Nat.add ec95076_5935_1_1114 ec95076_5935_1_1049

@[reducible] noncomputable def ec95076_5935_1_1245 :
    Nat :=
  Nat.add ec95076_5935_1_1115 ec95076_5935_1_1063

@[reducible] noncomputable def ec95076_5935_1_1250 :
    Nat :=
  Nat.add ec95076_5935_1_1107 ec95076_5935_1_1108

@[reducible] noncomputable def ec95076_5935_1_1251 :
    Nat :=
  Nat.add ec95076_5935_1_970 ec95076_5935_1_1186

@[reducible] noncomputable def ec95076_5935_1_1254 :
    Nat :=
  Nat.add ec95076_5935_1_1149 ec95076_5935_1_1062

@[reducible] noncomputable def ec95076_5935_1_1260 :
    Nat :=
  Nat.add ec95076_5935_1_1011 ec95076_5935_1_1201

@[reducible] noncomputable def ec95076_5935_1_1265 :
    Nat :=
  Nat.add ec95076_5935_1_1197 ec95076_5935_1_1036

@[reducible] noncomputable def ec95076_5935_1_1266 :
    Nat :=
  Nat.add ec95076_5935_1_1072 ec95076_5935_1_1190

@[reducible] noncomputable def ec95076_5935_1_1268 :
    Nat :=
  Nat.add ec95076_5935_1_1004 ec95076_5935_1_1211

@[reducible] noncomputable def ec95076_5935_1_1270 :
    Nat :=
  Nat.add ec95076_5935_1_1175 ec95076_5935_1_1118

@[reducible] noncomputable def ec95076_5935_1_1282 :
    Nat :=
  Nat.add ec95076_5935_1_1225 ec95076_5935_1_1086

@[reducible] noncomputable def ec95076_5935_1_1285 :
    Nat :=
  Nat.add ec95076_5935_1_1230 ec95076_5935_1_1095

@[reducible] noncomputable def ec95076_5935_1_1286 :
    Nat :=
  Nat.add ec95076_5935_1_977 ec95076_5935_1_1254

@[reducible] noncomputable def ec95076_5935_1_1290 :
    Nat :=
  Nat.add ec95076_5935_1_1130 ec95076_5935_1_1215

@[reducible] noncomputable def ec95076_5935_1_1296 :
    Nat :=
  Nat.add ec95076_5935_1_1157 ec95076_5935_1_1241

@[reducible] noncomputable def ec95076_5935_1_1297 :
    Nat :=
  Nat.add ec95076_5935_1_1008 ec95076_5935_1_1270

@[reducible] noncomputable def ec95076_5935_1_1303 :
    Nat :=
  Nat.add ec95076_5935_1_1162 ec95076_5935_1_1251

@[reducible] noncomputable def ec95076_5935_1_1305 :
    Nat :=
  Nat.add ec95076_5935_1_1106 ec95076_5935_1_1268

@[reducible] noncomputable def ec95076_5935_1_1316 :
    Nat :=
  Nat.add ec95076_5935_1_1204 ec95076_5935_1_1266

@[reducible] noncomputable def ec95076_5935_1_1320 :
    Nat :=
  Nat.add ec95076_5935_1_1179 ec95076_5935_1_1285

@[reducible] noncomputable def ec95076_5935_1_1328 :
    Nat :=
  Nat.add ec95076_5935_1_1265 ec95076_5935_1_1245

@[reducible] noncomputable def ec95076_5935_1_1348 :
    Nat :=
  Nat.add ec95076_5935_1_1232 ec95076_5935_1_1286

@[reducible] noncomputable def ec95076_5935_1_1353 :
    Nat :=
  Nat.add ec95076_5935_1_1181 ec95076_5935_1_1305

@[reducible] noncomputable def ec95076_5935_1_1361 :
    Nat :=
  Nat.add ec95076_5935_1_1260 ec95076_5935_1_1290

@[reducible] noncomputable def ec95076_5935_1_1364 :
    Nat :=
  Nat.add ec95076_5935_1_1250 ec95076_5935_1_1297

@[reducible] noncomputable def ec95076_5935_1_1374 :
    Nat :=
  Nat.add ec95076_5935_1_1282 ec95076_5935_1_1296

theorem ec95076_5935_1_1391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_5935_1_1385 q p l i P)

theorem ec95076_5935_1_1392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_5935_1_1385 q p l i P)

theorem ec95076_5935_1_1395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1385 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_5935_1_1385 q p l i P)

theorem ec95076_5935_1_1407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1400 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1400 q p l i P) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_5935_1_1400 q p l i P)

theorem ec95076_5935_1_1415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)

theorem ec95076_5935_1_1416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)

theorem ec95076_5935_1_1417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)

theorem ec95076_5935_1_1419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1601978250991949180452208640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1601978250991949180452208640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1601978250991949180452208640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)

theorem ec95076_5935_1_1420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) y l_1 → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add k l_1) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1426 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) y l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_5935_1_1418 q p l i P)

theorem ec95076_5935_1_1429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_5935_1_1418 q p l i P)

@[reducible] noncomputable def ec95076_5935_1_1438 :
    Nat :=
  Nat.add ec95076_5935_1_1303 ec95076_5935_1_1348

@[reducible] noncomputable def ec95076_5935_1_1440 :
    Nat :=
  Nat.add ec95076_5935_1_1320 ec95076_5935_1_1316

theorem ec95076_5935_1_1442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)

theorem ec95076_5935_1_1444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)

theorem ec95076_5935_1_1445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)

theorem ec95076_5935_1_1446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3223299056843315395765993472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3223299056843315395765993472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3223299056843315395765993472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)

theorem ec95076_5935_1_1447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) y l_1 → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) y l_1 → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add k l_1) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) y l_1 → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) y l_1 → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add k l_1) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) y l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_5935_1_1443 q p l i P)

theorem ec95076_5935_1_1459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (y : Real) (k l_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_622 P) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) y l_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) y) (Nat.add k l_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1454 q p l i P (ec95076_5935_1_622 P)

@[reducible] noncomputable def ec95076_5935_1_1461 :
    Nat :=
  Nat.add ec95076_5935_1_1328 ec95076_5935_1_1361

@[reducible] noncomputable def ec95076_5935_1_1464 :
    Nat :=
  Nat.add ec95076_5935_1_1353 ec95076_5935_1_1364

@[reducible] noncomputable def ec95076_5935_1_1473 :
    Nat :=
  Nat.add ec95076_5935_1_1374 ec95076_5935_1_1440

theorem ec95076_5935_1_1476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_512 (ec95076_5935_1_1376 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_512 (ec95076_5935_1_433 q p) (ec95076_5935_1_1376 q p l i P) (ec95076_5935_1_1415 q p l i P)

theorem ec95076_5935_1_1478 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_561 (ec95076_5935_1_1436 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_561 (ec95076_5935_1_433 q p) (ec95076_5935_1_1436 q p l i P) (ec95076_5935_1_1442 q p l i P)

theorem ec95076_5935_1_1486 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_504 (ec95076_5935_1_1371 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_504 (ec95076_5935_1_409 q p) (ec95076_5935_1_1371 q p l i P) (ec95076_5935_1_1476 q p l i P)

theorem ec95076_5935_1_1488 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_547 (ec95076_5935_1_1431 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_547 (ec95076_5935_1_409 q p) (ec95076_5935_1_1431 q p l i P) (ec95076_5935_1_1478 q p l i P)

theorem ec95076_5935_1_1495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_486 (ec95076_5935_1_1363 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_486 (ec95076_5935_1_394 q p) (ec95076_5935_1_1363 q p l i P) (ec95076_5935_1_1486 q p l i P)

theorem ec95076_5935_1_1500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_527 (ec95076_5935_1_1384 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_527 (ec95076_5935_1_394 q p) (ec95076_5935_1_1384 q p l i P) (ec95076_5935_1_1488 q p l i P)

theorem ec95076_5935_1_1502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_468 (ec95076_5935_1_1359 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_468 ec95076_5935_1_46 (ec95076_5935_1_1359 q p l i P) (ec95076_5935_1_1495 q p l i P)

theorem ec95076_5935_1_1507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_439 (ec95076_5935_1_1350 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_439 ec95076_5935_1_44 (ec95076_5935_1_1350 q p l i P) (ec95076_5935_1_1502 q p l i P)

theorem ec95076_5935_1_1509 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_520 (ec95076_5935_1_1380 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_520 ec95076_5935_1_46 (ec95076_5935_1_1380 q p l i P) (ec95076_5935_1_1500 q p l i P)

theorem ec95076_5935_1_1523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_434 (ec95076_5935_1_1331 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_434 ec95076_5935_1_48 (ec95076_5935_1_1331 q p l i P) (ec95076_5935_1_1507 q p l i P)

theorem ec95076_5935_1_1524 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) ec95076_5935_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_434) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_434 ec95076_5935_1_48 (ec95076_5935_1_1331 q p l i P) (ec95076_5935_1_1507 q p l i P)

theorem ec95076_5935_1_1525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_434) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_434 ec95076_5935_1_48 (ec95076_5935_1_1331 q p l i P) (ec95076_5935_1_1507 q p l i P)

theorem ec95076_5935_1_1526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_5935_1_46) (Nat.mul (nat_lit 256) ec95076_5935_1_920) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1451 q p l i P ec95076_5935_1_46 ec95076_5935_1_920 (nat_lit 256) (ec95076_5935_1_1445 q p l i P ec95076_5935_1_520 ec95076_5935_1_46 (ec95076_5935_1_1380 q p l i P) (ec95076_5935_1_1500 q p l i P))

theorem ec95076_5935_1_1527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_5935_1_46)) (Nat.mul (nat_lit 4) ec95076_5935_1_926) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1452 q p l i P ec95076_5935_1_46 ec95076_5935_1_926 (nat_lit 4) (ec95076_5935_1_1444 q p l i P ec95076_5935_1_520 ec95076_5935_1_46 (ec95076_5935_1_1380 q p l i P) (ec95076_5935_1_1500 q p l i P))

theorem ec95076_5935_1_1531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_692 q p) ec95076_5935_1_704 → @Eq Real (ec95076_5935_1_692 q p) (ec95076_5935_1_640 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1123 ec95076_5935_1_704) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P (ec95076_5935_1_640 q p) (ec95076_5935_1_692 q p) ec95076_5935_1_1123 ec95076_5935_1_704 (ec95076_5935_1_1421 q p l i P (ec95076_5935_1_394 q p) (ec95076_5935_1_433 q p) ec95076_5935_1_851 ec95076_5935_1_883 (ec95076_5935_1_1416 q p l i P ec95076_5935_1_486 (ec95076_5935_1_394 q p) (ec95076_5935_1_1363 q p l i P) (ec95076_5935_1_1486 q p l i P)) (ec95076_5935_1_1416 q p l i P ec95076_5935_1_512 (ec95076_5935_1_433 q p) (ec95076_5935_1_1376 q p l i P) (ec95076_5935_1_1415 q p l i P)))

theorem ec95076_5935_1_1535 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_502 (ec95076_5935_1_1377 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_502 ec95076_5935_1_44 (ec95076_5935_1_1377 q p l i P) (ec95076_5935_1_1509 q p l i P)

theorem ec95076_5935_1_1536 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_502) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_502 ec95076_5935_1_44 (ec95076_5935_1_1377 q p l i P) (ec95076_5935_1_1509 q p l i P)

theorem ec95076_5935_1_1537 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) ec95076_5935_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_502) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_502 ec95076_5935_1_44 (ec95076_5935_1_1377 q p l i P) (ec95076_5935_1_1509 q p l i P)

theorem ec95076_5935_1_1543 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_5935_1_48)) (Nat.mul (nat_lit 4) ec95076_5935_1_818) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1425 q p l i P ec95076_5935_1_48 ec95076_5935_1_818 (nat_lit 4) (ec95076_5935_1_1525 q p l i P)

theorem ec95076_5935_1_1551 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_44 ec95076_5935_1_913 → @Eq Real ec95076_5935_1_44 ec95076_5935_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_937 ec95076_5935_1_913) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P ec95076_5935_1_85 ec95076_5935_1_44 ec95076_5935_1_937 ec95076_5935_1_913 (ec95076_5935_1_1527 q p l i P)

theorem ec95076_5935_1_1555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_407 ec95076_5935_1_45 (ec95076_5935_1_1324 q p l i P) (ec95076_5935_1_1523 q p l i P)

theorem ec95076_5935_1_1556 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_407 (ec95076_5935_1_1324 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_407 ec95076_5935_1_45 (ec95076_5935_1_1324 q p l i P) (ec95076_5935_1_1523 q p l i P)

theorem ec95076_5935_1_1557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) ec95076_5935_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_407) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_407 ec95076_5935_1_45 (ec95076_5935_1_1324 q p l i P) (ec95076_5935_1_1523 q p l i P)

theorem ec95076_5935_1_1565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_44) ec95076_5935_1_827 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_5935_1_101 ec95076_5935_1_44)) (Nat.add ec95076_5935_1_830 ec95076_5935_1_827) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1421 q p l i P ec95076_5935_1_101 ec95076_5935_1_44 ec95076_5935_1_830 ec95076_5935_1_827 (ec95076_5935_1_1543 q p l i P)

theorem ec95076_5935_1_1573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_537 ec95076_5935_1_742 → @Eq Real ec95076_5935_1_537 ec95076_5935_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_800 ec95076_5935_1_742) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P ec95076_5935_1_45 ec95076_5935_1_537 ec95076_5935_1_800 ec95076_5935_1_742 (ec95076_5935_1_1555 q p l i P)

theorem ec95076_5935_1_1574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) ec95076_5935_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_485) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_485 ec95076_5935_1_48 (ec95076_5935_1_1372 q p l i P) (ec95076_5935_1_1535 q p l i P)

theorem ec95076_5935_1_1575 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_485) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_485 ec95076_5935_1_48 (ec95076_5935_1_1372 q p l i P) (ec95076_5935_1_1535 q p l i P)

theorem ec95076_5935_1_1576 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_485 (ec95076_5935_1_1372 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_485 ec95076_5935_1_48 (ec95076_5935_1_1372 q p l i P) (ec95076_5935_1_1535 q p l i P)

theorem ec95076_5935_1_1587 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_378 (ec95076_5935_1_1306 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_378 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1306 q p l i P) (ec95076_5935_1_1556 q p l i P)

theorem ec95076_5935_1_1588 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_905 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_378 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1306 q p l i P) (ec95076_5935_1_1556 q p l i P)

theorem ec95076_5935_1_1589 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_905 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_378 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1306 q p l i P) (ec95076_5935_1_1556 q p l i P)

theorem ec95076_5935_1_1602 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_5935_1_48)) (Nat.mul (nat_lit 4) ec95076_5935_1_894) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1452 q p l i P ec95076_5935_1_48 ec95076_5935_1_894 (nat_lit 4) (ec95076_5935_1_1575 q p l i P)

theorem ec95076_5935_1_1608 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_864 q p P) ec95076_5935_1_1068 → @Eq Real (ec95076_5935_1_905 q p P) (ec95076_5935_1_864 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_783 ec95076_5935_1_1068) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1428 q p l i P (ec95076_5935_1_905 q p P) (ec95076_5935_1_864 q p P) ec95076_5935_1_783 ec95076_5935_1_1068 (ec95076_5935_1_1588 q p l i P)

theorem ec95076_5935_1_1614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_812 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_366) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_366 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1289 q p l i P) (ec95076_5935_1_1587 q p l i P)

theorem ec95076_5935_1_1615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_366 (ec95076_5935_1_1289 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_366 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1289 q p l i P) (ec95076_5935_1_1587 q p l i P)

theorem ec95076_5935_1_1616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_812 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_366) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_366 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1289 q p l i P) (ec95076_5935_1_1587 q p l i P)

theorem ec95076_5935_1_1617 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_460 (ec95076_5935_1_1368 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_460 ec95076_5935_1_45 (ec95076_5935_1_1368 q p l i P) (ec95076_5935_1_1576 q p l i P)

theorem ec95076_5935_1_1618 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_460) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_460 ec95076_5935_1_45 (ec95076_5935_1_1368 q p l i P) (ec95076_5935_1_1576 q p l i P)

theorem ec95076_5935_1_1619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) ec95076_5935_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_460) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_460 ec95076_5935_1_45 (ec95076_5935_1_1368 q p l i P) (ec95076_5935_1_1576 q p l i P)

theorem ec95076_5935_1_1628 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_44) ec95076_5935_1_916 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_5935_1_101 ec95076_5935_1_44)) (Nat.add ec95076_5935_1_912 ec95076_5935_1_916) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1455 q p l i P ec95076_5935_1_101 ec95076_5935_1_44 ec95076_5935_1_912 ec95076_5935_1_916 (ec95076_5935_1_1602 q p l i P)

theorem ec95076_5935_1_1629 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_812 q p l i P)) (Nat.mul (nat_lit 2) ec95076_5935_1_756) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1422 q p l i P (ec95076_5935_1_812 q p l i P) ec95076_5935_1_756 (nat_lit 2) (ec95076_5935_1_1614 q p l i P)

theorem ec95076_5935_1_1634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_905 q p P) ec95076_5935_1_774 → @LT.lt Real Real.instLT (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_768 ec95076_5935_1_774) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1424 q p l i P (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) ec95076_5935_1_768 ec95076_5935_1_774 (ec95076_5935_1_1616 q p l i P)

theorem ec95076_5935_1_1635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_955 q p l i P) ec95076_5935_1_989 → @Eq Real (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_768 ec95076_5935_1_989) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1428 q p l i P (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) ec95076_5935_1_768 ec95076_5935_1_989 (ec95076_5935_1_1616 q p l i P)

theorem ec95076_5935_1_1637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_353) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_353 ec95076_5935_1_537 (ec95076_5935_1_1269 q p l i P) (ec95076_5935_1_1615 q p l i P)

theorem ec95076_5935_1_1638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_353 (ec95076_5935_1_1269 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_353 ec95076_5935_1_537 (ec95076_5935_1_1269 q p l i P) (ec95076_5935_1_1615 q p l i P)

theorem ec95076_5935_1_1639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) ec95076_5935_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_353) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_353 ec95076_5935_1_537 (ec95076_5935_1_1269 q p l i P) (ec95076_5935_1_1615 q p l i P)

theorem ec95076_5935_1_1645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_537 ec95076_5935_1_820 → @Eq Real ec95076_5935_1_537 ec95076_5935_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_878 ec95076_5935_1_820) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P ec95076_5935_1_45 ec95076_5935_1_537 ec95076_5935_1_878 ec95076_5935_1_820 (ec95076_5935_1_1618 q p l i P)

theorem ec95076_5935_1_1651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_684 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_445) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_445 (ec95076_5935_1_684 q p) (ec95076_5935_1_1355 q p l i P) (ec95076_5935_1_1617 q p l i P)

theorem ec95076_5935_1_1652 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_684 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_445) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_445 (ec95076_5935_1_684 q p) (ec95076_5935_1_1355 q p l i P) (ec95076_5935_1_1617 q p l i P)

theorem ec95076_5935_1_1653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_445 (ec95076_5935_1_1355 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_445 (ec95076_5935_1_684 q p) (ec95076_5935_1_1355 q p l i P) (ec95076_5935_1_1617 q p l i P)

theorem ec95076_5935_1_1658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_74 q p) ec95076_5935_1_588 → @LE.le Real Real.instLE ec95076_5935_1_537 (ec95076_5935_1_74 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_733 ec95076_5935_1_588) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1426 q p l i P ec95076_5935_1_537 (ec95076_5935_1_74 q p) ec95076_5935_1_733 ec95076_5935_1_588 (ec95076_5935_1_1637 q p l i P)

theorem ec95076_5935_1_1664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_692 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_333) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_333 (ec95076_5935_1_692 q p) (ec95076_5935_1_1237 q p l i P) (ec95076_5935_1_1638 q p l i P)

theorem ec95076_5935_1_1665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_692 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_333) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_333 (ec95076_5935_1_692 q p) (ec95076_5935_1_1237 q p l i P) (ec95076_5935_1_1638 q p l i P)

theorem ec95076_5935_1_1666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_333 (ec95076_5935_1_1237 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_333 (ec95076_5935_1_692 q p) (ec95076_5935_1_1237 q p l i P) (ec95076_5935_1_1638 q p l i P)

theorem ec95076_5935_1_1674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_433 q p) ec95076_5935_1_48)) (Nat.add ec95076_5935_1_950 ec95076_5935_1_894) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1455 q p l i P (ec95076_5935_1_433 q p) ec95076_5935_1_48 ec95076_5935_1_950 ec95076_5935_1_894 (ec95076_5935_1_1444 q p l i P ec95076_5935_1_561 (ec95076_5935_1_433 q p) (ec95076_5935_1_1436 q p l i P) (ec95076_5935_1_1442 q p l i P)) (ec95076_5935_1_1575 q p l i P)

theorem ec95076_5935_1_1677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_154 q p l i P) ec95076_5935_1_760 → @LE.le Real Real.instLE (ec95076_5935_1_684 q p) (ec95076_5935_1_154 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_875 ec95076_5935_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1453 q p l i P (ec95076_5935_1_684 q p) (ec95076_5935_1_154 q p l i P) ec95076_5935_1_875 ec95076_5935_1_760 (ec95076_5935_1_1652 q p l i P)

theorem ec95076_5935_1_1678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_5935_1_692 q p))) (Nat.mul (nat_lit 65536) ec95076_5935_1_707) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1425 q p l i P (ec95076_5935_1_692 q p) ec95076_5935_1_707 (nat_lit 65536) (ec95076_5935_1_1665 q p l i P)

theorem ec95076_5935_1_1685 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_622 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_307) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_307 (ec95076_5935_1_622 P) (ec95076_5935_1_1188 q p l i P) (ec95076_5935_1_1666 q p l i P)

theorem ec95076_5935_1_1686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_307) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_307 (ec95076_5935_1_622 P) (ec95076_5935_1_1188 q p l i P) (ec95076_5935_1_1666 q p l i P)

theorem ec95076_5935_1_1687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_307 (ec95076_5935_1_1188 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_307 (ec95076_5935_1_622 P) (ec95076_5935_1_1188 q p l i P) (ec95076_5935_1_1666 q p l i P)

theorem ec95076_5935_1_1699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_44 ec95076_5935_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_861 ec95076_5935_1_824) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P ec95076_5935_1_85 ec95076_5935_1_44 ec95076_5935_1_861 ec95076_5935_1_824 (ec95076_5935_1_1425 q p l i P ec95076_5935_1_46 ec95076_5935_1_845 (nat_lit 4) (ec95076_5935_1_1416 q p l i P ec95076_5935_1_468 ec95076_5935_1_46 (ec95076_5935_1_1359 q p l i P) (ec95076_5935_1_1495 q p l i P))) (ec95076_5935_1_1419 q p l i P ec95076_5935_1_439 ec95076_5935_1_44 (ec95076_5935_1_1350 q p l i P) (ec95076_5935_1_1502 q p l i P))

theorem ec95076_5935_1_1703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_641 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_424) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_424 (ec95076_5935_1_641 P) (ec95076_5935_1_1329 q p l i P) (ec95076_5935_1_1653 q p l i P)

theorem ec95076_5935_1_1704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_424) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_424 (ec95076_5935_1_641 P) (ec95076_5935_1_1329 q p l i P) (ec95076_5935_1_1653 q p l i P)

theorem ec95076_5935_1_1705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_424 (ec95076_5935_1_1329 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_424 (ec95076_5935_1_641 P) (ec95076_5935_1_1329 q p l i P) (ec95076_5935_1_1653 q p l i P)

theorem ec95076_5935_1_1712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_684 q p) ec95076_5935_1_874 → @Eq Real (ec95076_5935_1_684 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_433 q p) ec95076_5935_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1154 ec95076_5935_1_874) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_433 q p) ec95076_5935_1_48) (ec95076_5935_1_684 q p) ec95076_5935_1_1154 ec95076_5935_1_874 (ec95076_5935_1_1674 q p l i P)

theorem ec95076_5935_1_1714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_5935_1_622 P))) (Nat.mul (nat_lit 4) ec95076_5935_1_683) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1425 q p l i P (ec95076_5935_1_622 P) ec95076_5935_1_683 (nat_lit 4) (ec95076_5935_1_1686 q p l i P)

theorem ec95076_5935_1_1715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_661 q p) ec95076_5935_1_144) ec95076_5935_1_979 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_5935_1_692 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_661 q p) ec95076_5935_1_144) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_744 ec95076_5935_1_979) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1424 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_5935_1_692 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_661 q p) ec95076_5935_1_144) ec95076_5935_1_744 ec95076_5935_1_979 (ec95076_5935_1_1678 q p l i P)

theorem ec95076_5935_1_1716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_234 (ec95076_5935_1_1073 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_234 (ec95076_5935_1_661 q p) (ec95076_5935_1_1073 q p l i P) (ec95076_5935_1_1687 q p l i P)

theorem ec95076_5935_1_1717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_661 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_234) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_234 (ec95076_5935_1_661 q p) (ec95076_5935_1_1073 q p l i P) (ec95076_5935_1_1687 q p l i P)

theorem ec95076_5935_1_1718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_234) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_234 (ec95076_5935_1_661 q p) (ec95076_5935_1_1073 q p l i P) (ec95076_5935_1_1687 q p l i P)

theorem ec95076_5935_1_1722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_409 q p) ec95076_5935_1_871 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)) (Nat.add ec95076_5935_1_673 ec95076_5935_1_871) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1427 q p l i P (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p) ec95076_5935_1_673 ec95076_5935_1_871 (ec95076_5935_1_1685 q p l i P)

theorem ec95076_5935_1_1734 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_5935_1_641 P))) (Nat.mul (nat_lit 65536) ec95076_5935_1_862) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1452 q p l i P (ec95076_5935_1_641 P) ec95076_5935_1_862 (nat_lit 65536) (ec95076_5935_1_1703 q p l i P)

theorem ec95076_5935_1_1736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_414 ec95076_5935_1_718 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_641 P) ec95076_5935_1_414) (Nat.add ec95076_5935_1_863 ec95076_5935_1_718) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1454 q p l i P (ec95076_5935_1_641 P) ec95076_5935_1_414 ec95076_5935_1_863 ec95076_5935_1_718 (ec95076_5935_1_1704 q p l i P)

theorem ec95076_5935_1_1737 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_905 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_411) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_411 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1310 q p l i P) (ec95076_5935_1_1705 q p l i P)

theorem ec95076_5935_1_1738 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_411 (ec95076_5935_1_1310 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_411 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1310 q p l i P) (ec95076_5935_1_1705 q p l i P)

theorem ec95076_5935_1_1739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_905 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_411) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_411 (ec95076_5935_1_905 q p P) (ec95076_5935_1_1310 q p l i P) (ec95076_5935_1_1705 q p l i P)

theorem ec95076_5935_1_1741 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_196 (ec95076_5935_1_930 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_196 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_930 q p) (ec95076_5935_1_1716 q p l i P)

theorem ec95076_5935_1_1742 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_494 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_196) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_196 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_930 q p) (ec95076_5935_1_1716 q p l i P)

theorem ec95076_5935_1_1743 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_494 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_196) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_196 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_930 q p) (ec95076_5935_1_1716 q p l i P)

theorem ec95076_5935_1_1747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_144 ec95076_5935_1_564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_661 q p) ec95076_5935_1_144) (Nat.add ec95076_5935_1_647 ec95076_5935_1_564) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1427 q p l i P (ec95076_5935_1_661 q p) ec95076_5935_1_144 ec95076_5935_1_647 ec95076_5935_1_564 (ec95076_5935_1_1718 q p l i P)

theorem ec95076_5935_1_1760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_726 P) ec95076_5935_1_1018 → @LT.lt Real Real.instLT (ec95076_5935_1_668 P) (ec95076_5935_1_726 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_872 ec95076_5935_1_1018) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1448 q p l i P (ec95076_5935_1_668 P) (ec95076_5935_1_726 P) ec95076_5935_1_872 ec95076_5935_1_1018 (ec95076_5935_1_1734 q p l i P)

theorem ec95076_5935_1_1762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_118) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_118 ec95076_5935_1_376 (ec95076_5935_1_663 q p) (ec95076_5935_1_1741 q p l i P)

theorem ec95076_5935_1_1763 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_118 (ec95076_5935_1_663 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_118 ec95076_5935_1_376 (ec95076_5935_1_663 q p) (ec95076_5935_1_1741 q p l i P)

theorem ec95076_5935_1_1764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) ec95076_5935_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_118) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_118 ec95076_5935_1_376 (ec95076_5935_1_663 q p) (ec95076_5935_1_1741 q p l i P)

theorem ec95076_5935_1_1769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_678 q p) ec95076_5935_1_654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p)) (Nat.add ec95076_5935_1_627 ec95076_5935_1_654) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1427 q p l i P (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p) ec95076_5935_1_627 ec95076_5935_1_654 (ec95076_5935_1_1743 q p l i P)

theorem ec95076_5935_1_1770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_5935_1_101 ec95076_5935_1_44)) (Nat.add ec95076_5935_1_830 ec95076_5935_1_827) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1565 q p l i P (ec95076_5935_1_1416 q p l i P ec95076_5935_1_439 ec95076_5935_1_44 (ec95076_5935_1_1350 q p l i P) (ec95076_5935_1_1502 q p l i P))

theorem ec95076_5935_1_1772 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_825 q p l i P) ec95076_5935_1_788 → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_825 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_632 ec95076_5935_1_788) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1426 q p l i P (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_825 q p l i P) ec95076_5935_1_632 ec95076_5935_1_788 (ec95076_5935_1_1742 q p l i P)

theorem ec95076_5935_1_1774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_864 q p P) ec95076_5935_1_1122 → @Eq Real (ec95076_5935_1_905 q p P) (ec95076_5935_1_864 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_846 ec95076_5935_1_1122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1449 q p l i P (ec95076_5935_1_905 q p P) (ec95076_5935_1_864 q p P) ec95076_5935_1_846 ec95076_5935_1_1122 (ec95076_5935_1_1739 q p l i P)

theorem ec95076_5935_1_1779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_812 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_377) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_377 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1292 q p l i P) (ec95076_5935_1_1738 q p l i P)

theorem ec95076_5935_1_1780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_812 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_377) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_377 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1292 q p l i P) (ec95076_5935_1_1738 q p l i P)

theorem ec95076_5935_1_1781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_377 (ec95076_5935_1_1292 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_377 (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_1292 q p l i P) (ec95076_5935_1_1738 q p l i P)

theorem ec95076_5935_1_1782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_57 (ec95076_5935_1_534 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_57 (ec95076_5935_1_74 q p) (ec95076_5935_1_534 q p) (ec95076_5935_1_1763 q p l i P)

theorem ec95076_5935_1_1786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_74 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_57 (ec95076_5935_1_74 q p) (ec95076_5935_1_534 q p) (ec95076_5935_1_1763 q p l i P)

theorem ec95076_5935_1_1787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_74 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_57 (ec95076_5935_1_74 q p) (ec95076_5935_1_534 q p) (ec95076_5935_1_1763 q p l i P)

theorem ec95076_5935_1_1788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_5935_1_376)) (Nat.mul (nat_lit 594) ec95076_5935_1_615) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1425 q p l i P ec95076_5935_1_376 ec95076_5935_1_615 (nat_lit 594) (ec95076_5935_1_1762 q p l i P)

theorem ec95076_5935_1_1791 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_48 ec95076_5935_1_814 → @Eq Real ec95076_5935_1_48 ec95076_5935_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_615 ec95076_5935_1_814) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P ec95076_5935_1_376 ec95076_5935_1_48 ec95076_5935_1_615 ec95076_5935_1_814 (ec95076_5935_1_1762 q p l i P)

theorem ec95076_5935_1_1796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_45 ec95076_5935_1_803 → @Eq Real ec95076_5935_1_45 ec95076_5935_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1094 ec95076_5935_1_803) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P ec95076_5935_1_260 ec95076_5935_1_45 ec95076_5935_1_1094 ec95076_5935_1_803 (ec95076_5935_1_1770 q p l i P)

theorem ec95076_5935_1_1801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_812 q p l i P)) (Nat.mul (nat_lit 2) ec95076_5935_1_837) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1451 q p l i P (ec95076_5935_1_812 q p l i P) ec95076_5935_1_837 (nat_lit 2) (ec95076_5935_1_1780 q p l i P)

theorem ec95076_5935_1_1802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_44 ec95076_5935_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_937 ec95076_5935_1_913) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1551 q p l i P (ec95076_5935_1_1537 q p l i P)

theorem ec95076_5935_1_1805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_905 q p P) ec95076_5935_1_847 → @LT.lt Real Real.instLT (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_835 ec95076_5935_1_847) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1448 q p l i P (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) ec95076_5935_1_835 ec95076_5935_1_847 (ec95076_5935_1_1779 q p l i P)

theorem ec95076_5935_1_1809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_389 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 ec95076_5935_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P ec95076_5935_1_20 (ec95076_5935_1_389 q p) ec95076_5935_1_237 (ec95076_5935_1_1782 q p l i P)

theorem ec95076_5935_1_1810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (ec95076_5935_1_389 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 ec95076_5935_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P ec95076_5935_1_20 (ec95076_5935_1_389 q p) ec95076_5935_1_237 (ec95076_5935_1_1782 q p l i P)

theorem ec95076_5935_1_1811 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) ec95076_5935_1_20 ec95076_5935_1_237 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1417 q p l i P ec95076_5935_1_20 (ec95076_5935_1_389 q p) ec95076_5935_1_237 (ec95076_5935_1_1782 q p l i P)

theorem ec95076_5935_1_1814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_5935_1_74 q p)) (Nat.mul (nat_lit 3) ec95076_5935_1_588) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1422 q p l i P (ec95076_5935_1_74 q p) ec95076_5935_1_588 (nat_lit 3) (ec95076_5935_1_1786 q p l i P)

theorem ec95076_5935_1_1815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec95076_5935_1_74 q p))) (Nat.mul (nat_lit 20) ec95076_5935_1_589) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1425 q p l i P (ec95076_5935_1_74 q p) ec95076_5935_1_589 (nat_lit 20) (ec95076_5935_1_1787 q p l i P)

theorem ec95076_5935_1_1816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_955 q p l i P) ec95076_5935_1_1028 → @Eq Real (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_835 ec95076_5935_1_1028) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1449 q p l i P (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) ec95076_5935_1_835 ec95076_5935_1_1028 (ec95076_5935_1_1779 q p l i P)

theorem ec95076_5935_1_1818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) ec95076_5935_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_358 ec95076_5935_1_537 (ec95076_5935_1_1272 q p l i P) (ec95076_5935_1_1781 q p l i P)

theorem ec95076_5935_1_1819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_358 (ec95076_5935_1_1272 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_358 ec95076_5935_1_537 (ec95076_5935_1_1272 q p l i P) (ec95076_5935_1_1781 q p l i P)

theorem ec95076_5935_1_1820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_358) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_358 ec95076_5935_1_537 (ec95076_5935_1_1272 q p l i P) (ec95076_5935_1_1781 q p l i P)

theorem ec95076_5935_1_1822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_98 ec95076_5935_1_856 → @LE.le Real Real.instLE ec95076_5935_1_405 ec95076_5935_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_630 ec95076_5935_1_856) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1426 q p l i P ec95076_5935_1_405 ec95076_5935_1_98 ec95076_5935_1_630 ec95076_5935_1_856 (ec95076_5935_1_1788 q p l i P)

theorem ec95076_5935_1_1824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)) (Nat.add ec95076_5935_1_673 ec95076_5935_1_871) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1722 q p l i P (ec95076_5935_1_1419 q p l i P ec95076_5935_1_504 (ec95076_5935_1_409 q p) (ec95076_5935_1_1371 q p l i P) (ec95076_5935_1_1476 q p l i P))

theorem ec95076_5935_1_1826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_639 P)) (Nat.mul (nat_lit 4) ec95076_5935_1_683) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (Nat.add (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec95076_5935_1_683) ec95076_5935_1_627)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) s → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_639 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P) (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_639 P) ec95076_5935_1_627 (Nat.mul (nat_lit 4) ec95076_5935_1_683) (ec95076_5935_1_1743 q p l i P)

theorem ec95076_5935_1_1834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_531 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1416 q p l i P (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1601978250991949180452208640)) (ec95076_5935_1_1811 q p l i P)

theorem ec95076_5935_1_1835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) ec95076_5935_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_531 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1419 q p l i P (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1601978250991949180452208640)) (ec95076_5935_1_1811 q p l i P)

theorem ec95076_5935_1_1837 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_389 q p))) ec95076_5935_1_560 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_389 q p) ec95076_5935_1_560 (ec95076_5935_1_1810 q p l i P)

theorem ec95076_5935_1_1839 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_121 q p) ec95076_5935_1_619 → @Eq Real (ec95076_5935_1_389 q p) (ec95076_5935_1_121 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_559 ec95076_5935_1_619) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1428 q p l i P (ec95076_5935_1_389 q p) (ec95076_5935_1_121 q p) ec95076_5935_1_559 ec95076_5935_1_619 (ec95076_5935_1_1809 q p l i P)

theorem ec95076_5935_1_1841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_394 q p) ec95076_5935_1_859 → @Eq Real (ec95076_5935_1_394 q p) (ec95076_5935_1_133 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_607 ec95076_5935_1_859) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P (ec95076_5935_1_133 q p) (ec95076_5935_1_394 q p) ec95076_5935_1_607 ec95076_5935_1_859 (ec95076_5935_1_1815 q p l i P)

theorem ec95076_5935_1_1843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_74 q p) ec95076_5935_1_651 → @LE.le Real Real.instLE ec95076_5935_1_537 (ec95076_5935_1_74 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_816 ec95076_5935_1_651) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1453 q p l i P ec95076_5935_1_537 (ec95076_5935_1_74 q p) ec95076_5935_1_816 ec95076_5935_1_651 (ec95076_5935_1_1820 q p l i P)

theorem ec95076_5935_1_1845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_351 (ec95076_5935_1_1248 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_351 (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_1248 q p l i P) (ec95076_5935_1_1819 q p l i P)

theorem ec95076_5935_1_1846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_513 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_351) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_351 (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_1248 q p l i P) (ec95076_5935_1_1819 q p l i P)

theorem ec95076_5935_1_1847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_513 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_351) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_351 (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_1248 q p l i P) (ec95076_5935_1_1819 q p l i P)

theorem ec95076_5935_1_1857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec95076_5935_1_96) (Nat.mul (nat_lit 1048576) ec95076_5935_1_546) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1422 q p l i P ec95076_5935_1_96 ec95076_5935_1_546 (nat_lit 1048576) (ec95076_5935_1_1835 q p l i P)

theorem ec95076_5935_1_1859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_376 ec95076_5935_1_609 → @Eq Real ec95076_5935_1_376 ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_548 ec95076_5935_1_609) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P ec95076_5935_1_96 ec95076_5935_1_376 ec95076_5935_1_548 ec95076_5935_1_609 (ec95076_5935_1_1834 q p l i P)

theorem ec95076_5935_1_1861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (ec95076_5935_1_433 q p) ec95076_5935_1_885 → @Eq Real (ec95076_5935_1_433 q p) (ec95076_5935_1_402 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_560 ec95076_5935_1_885) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1429 q p l i P (ec95076_5935_1_402 q p) (ec95076_5935_1_433 q p) ec95076_5935_1_560 ec95076_5935_1_885 (ec95076_5935_1_1837 q p l i P)

theorem ec95076_5935_1_1873 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add (nat_lit 0) ec95076_5935_1_546) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1424 q p l i P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_5935_1_96 (nat_lit 0) ec95076_5935_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_5935_1_1418 q p l i P)) (ec95076_5935_1_1835 q p l i P)

theorem ec95076_5935_1_1874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add (nat_lit 0) ec95076_5935_1_546) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1873 q p l i P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec95076_5935_1_1875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_320) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_320 (ec95076_5935_1_622 P) (ec95076_5935_1_1207 q p l i P) (ec95076_5935_1_1845 q p l i P)

theorem ec95076_5935_1_1876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_622 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_320) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_320 (ec95076_5935_1_622 P) (ec95076_5935_1_1207 q p l i P) (ec95076_5935_1_1845 q p l i P)

theorem ec95076_5935_1_1877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_320 (ec95076_5935_1_1207 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_320 (ec95076_5935_1_622 P) (ec95076_5935_1_1207 q p l i P) (ec95076_5935_1_1845 q p l i P)

theorem ec95076_5935_1_1878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_876 P) ec95076_5935_1_1070 → @LE.le Real Real.instLE (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_876 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_807 ec95076_5935_1_1070) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1453 q p l i P (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_876 P) ec95076_5935_1_807 ec95076_5935_1_1070 (ec95076_5935_1_1847 q p l i P)

theorem ec95076_5935_1_1889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 126804984798015713278164990)) ec95076_5935_1_574) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_574 Bool.true (nat_lit 126804984798015713278164990) (ec95076_5935_1_1874 q p l i P)

theorem ec95076_5935_1_1891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_5935_1_101 ec95076_5935_1_44)) (Nat.add ec95076_5935_1_912 ec95076_5935_1_916) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1628 q p l i P (ec95076_5935_1_1536 q p l i P)

theorem ec95076_5935_1_1893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P))) (Nat.mul (nat_lit 2) ec95076_5935_1_789) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1452 q p l i P (ec95076_5935_1_622 P) ec95076_5935_1_789 (nat_lit 2) (ec95076_5935_1_1875 q p l i P)

theorem ec95076_5935_1_1894 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_144 ec95076_5935_1_635 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) ec95076_5935_1_144) (Nat.add ec95076_5935_1_775 ec95076_5935_1_635) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1459 q p l i P ec95076_5935_1_144 ec95076_5935_1_775 ec95076_5935_1_635 (ec95076_5935_1_1876 q p l i P)

theorem ec95076_5935_1_1897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_300 (ec95076_5935_1_1187 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_300 (ec95076_5935_1_154 q p l i P) (ec95076_5935_1_1187 q p l i P) (ec95076_5935_1_1877 q p l i P)

theorem ec95076_5935_1_1898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_154 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_300) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_300 (ec95076_5935_1_154 q p l i P) (ec95076_5935_1_1187 q p l i P) (ec95076_5935_1_1877 q p l i P)

theorem ec95076_5935_1_1899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_154 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_300) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_300 (ec95076_5935_1_154 q p l i P) (ec95076_5935_1_1187 q p l i P) (ec95076_5935_1_1877 q p l i P)

theorem ec95076_5935_1_1900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_409 q p) ec95076_5935_1_944 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)) (Nat.add ec95076_5935_1_775 ec95076_5935_1_944) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1459 q p l i P (ec95076_5935_1_409 q p) ec95076_5935_1_775 ec95076_5935_1_944 (ec95076_5935_1_1876 q p l i P)

theorem ec95076_5935_1_1908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_433 q p) (ec95076_5935_1_402 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_560 ec95076_5935_1_885) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1861 q p l i P (ec95076_5935_1_1419 q p l i P ec95076_5935_1_512 (ec95076_5935_1_433 q p) (ec95076_5935_1_1376 q p l i P) (ec95076_5935_1_1415 q p l i P))

theorem ec95076_5935_1_1911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_692 q p) (ec95076_5935_1_640 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1123 ec95076_5935_1_704) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1531 q p l i P (ec95076_5935_1_1664 q p l i P)

theorem ec95076_5935_1_1913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_45 ec95076_5935_1_886 → @Eq Real ec95076_5935_1_45 ec95076_5935_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1145 ec95076_5935_1_886) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P ec95076_5935_1_260 ec95076_5935_1_45 ec95076_5935_1_1145 ec95076_5935_1_886 (ec95076_5935_1_1891 q p l i P)

theorem ec95076_5935_1_1917 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_233) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_233 (ec95076_5935_1_661 q p) (ec95076_5935_1_1071 q p l i P) (ec95076_5935_1_1897 q p l i P)

theorem ec95076_5935_1_1918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_661 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_233) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_233 (ec95076_5935_1_661 q p) (ec95076_5935_1_1071 q p l i P) (ec95076_5935_1_1897 q p l i P)

theorem ec95076_5935_1_1919 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_233 (ec95076_5935_1_1071 q p l i P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_233 (ec95076_5935_1_661 q p) (ec95076_5935_1_1071 q p l i P) (ec95076_5935_1_1897 q p l i P)

theorem ec95076_5935_1_1928 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_537 ec95076_5935_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_800 ec95076_5935_1_742) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1573 q p l i P (ec95076_5935_1_1639 q p l i P)

theorem ec95076_5935_1_1932 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_768 ec95076_5935_1_774) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1634 q p l i P (ec95076_5935_1_1589 q p l i P)

theorem ec95076_5935_1_1936 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_494 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_195) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_195 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_933 q p) (ec95076_5935_1_1919 q p l i P)

theorem ec95076_5935_1_1937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_494 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_195) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_195 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_933 q p) (ec95076_5935_1_1919 q p l i P)

theorem ec95076_5935_1_1938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_195 (ec95076_5935_1_933 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_195 (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_933 q p) (ec95076_5935_1_1919 q p l i P)

theorem ec95076_5935_1_1945 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_394 q p) (ec95076_5935_1_133 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_607 ec95076_5935_1_859) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1841 q p l i P (ec95076_5935_1_1419 q p l i P ec95076_5935_1_486 (ec95076_5935_1_394 q p) (ec95076_5935_1_1363 q p l i P) (ec95076_5935_1_1486 q p l i P))

theorem ec95076_5935_1_1949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_5935_1_431 q p) ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_887 ec95076_5935_1_546) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1424 q p l i P (ec95076_5935_1_431 q p) ec95076_5935_1_96 ec95076_5935_1_887 ec95076_5935_1_546 (ec95076_5935_1_1425 q p l i P (ec95076_5935_1_409 q p) ec95076_5935_1_870 (nat_lit 18446744073709551616) (ec95076_5935_1_1416 q p l i P ec95076_5935_1_504 (ec95076_5935_1_409 q p) (ec95076_5935_1_1371 q p l i P) (ec95076_5935_1_1476 q p l i P))) (ec95076_5935_1_1835 q p l i P)

theorem ec95076_5935_1_1951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) ec95076_5935_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_117 ec95076_5935_1_376 (ec95076_5935_1_662 q p) (ec95076_5935_1_1938 q p l i P)

theorem ec95076_5935_1_1952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_117 (ec95076_5935_1_662 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_117 ec95076_5935_1_376 (ec95076_5935_1_662 q p) (ec95076_5935_1_1938 q p l i P)

theorem ec95076_5935_1_1953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_117 ec95076_5935_1_376 (ec95076_5935_1_662 q p) (ec95076_5935_1_1938 q p l i P)

theorem ec95076_5935_1_1957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_678 q p) ec95076_5935_1_724 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p)) (Nat.add ec95076_5935_1_695 ec95076_5935_1_724) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1454 q p l i P (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p) ec95076_5935_1_695 ec95076_5935_1_724 (ec95076_5935_1_1936 q p l i P)

theorem ec95076_5935_1_1959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_825 q p l i P) ec95076_5935_1_848 → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_825 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_699 ec95076_5935_1_848) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1453 q p l i P (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_825 q p l i P) ec95076_5935_1_699 ec95076_5935_1_848 (ec95076_5935_1_1937 q p l i P)

theorem ec95076_5935_1_1963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_5935_1_405 ec95076_5935_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_630 ec95076_5935_1_856) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1822 q p l i P (ec95076_5935_1_1422 q p l i P ec95076_5935_1_46 ec95076_5935_1_843 (nat_lit 256) (ec95076_5935_1_1419 q p l i P ec95076_5935_1_468 ec95076_5935_1_46 (ec95076_5935_1_1359 q p l i P) (ec95076_5935_1_1495 q p l i P)))

theorem ec95076_5935_1_1969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_55 (ec95076_5935_1_541 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_55 (ec95076_5935_1_74 q p) (ec95076_5935_1_541 q p) (ec95076_5935_1_1952 q p l i P)

theorem ec95076_5935_1_1970 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_74 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_55 (ec95076_5935_1_74 q p) (ec95076_5935_1_541 q p) (ec95076_5935_1_1952 q p l i P)

theorem ec95076_5935_1_1971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_74 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_55 (ec95076_5935_1_74 q p) (ec95076_5935_1_541 q p) (ec95076_5935_1_1952 q p l i P)

theorem ec95076_5935_1_1972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_5935_1_376)) (Nat.mul (nat_lit 594) ec95076_5935_1_680) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1452 q p l i P ec95076_5935_1_376 ec95076_5935_1_680 (nat_lit 594) (ec95076_5935_1_1953 q p l i P)

theorem ec95076_5935_1_1973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec95076_5935_1_376) (Nat.mul (nat_lit 2) ec95076_5935_1_670) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1451 q p l i P ec95076_5935_1_376 ec95076_5935_1_670 (nat_lit 2) (ec95076_5935_1_1951 q p l i P)

theorem ec95076_5935_1_1974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_48 ec95076_5935_1_897 → @Eq Real ec95076_5935_1_48 ec95076_5935_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_680 ec95076_5935_1_897) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P ec95076_5935_1_376 ec95076_5935_1_48 ec95076_5935_1_680 ec95076_5935_1_897 (ec95076_5935_1_1953 q p l i P)

theorem ec95076_5935_1_1983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) (ec95076_5935_1_409 q p)) (Nat.add ec95076_5935_1_775 ec95076_5935_1_944) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1900 q p l i P (ec95076_5935_1_1445 q p l i P ec95076_5935_1_547 (ec95076_5935_1_409 q p) (ec95076_5935_1_1431 q p l i P) (ec95076_5935_1_1478 q p l i P))

theorem ec95076_5935_1_1988 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_48 ec95076_5935_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_615 ec95076_5935_1_814) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1791 q p l i P (ec95076_5935_1_1524 q p l i P)

theorem ec95076_5935_1_1989 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_615 ec95076_5935_1_814) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1988 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec95076_5935_1_1992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P))) (Nat.mul (nat_lit 2) ec95076_5935_1_789) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (Nat.add (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec95076_5935_1_789) (ec95076_5935_1_597 ec95076_5935_1_233))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) Bool.true → @LT.lt Real Real.instLT (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P)) (ec95076_5935_1_597 ec95076_5935_1_233) (Nat.mul (nat_lit 2) ec95076_5935_1_789) (ec95076_5935_1_1917 q p l i P)

theorem ec95076_5935_1_1994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P) ec95076_5935_1_31 ec95076_5935_1_236 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1446 q p l i P ec95076_5935_1_31 (ec95076_5935_1_389 q p) ec95076_5935_1_236 (ec95076_5935_1_1969 q p l i P)

theorem ec95076_5935_1_1995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (ec95076_5935_1_389 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 ec95076_5935_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P ec95076_5935_1_31 (ec95076_5935_1_389 q p) ec95076_5935_1_236 (ec95076_5935_1_1969 q p l i P)

theorem ec95076_5935_1_1996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_389 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 ec95076_5935_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P ec95076_5935_1_31 (ec95076_5935_1_389 q p) ec95076_5935_1_236 (ec95076_5935_1_1969 q p l i P)

theorem ec95076_5935_1_1998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec95076_5935_1_74 q p))) (Nat.mul (nat_lit 20) ec95076_5935_1_658) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1452 q p l i P (ec95076_5935_1_74 q p) ec95076_5935_1_658 (nat_lit 20) (ec95076_5935_1_1970 q p l i P)

theorem ec95076_5935_1_1999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_5935_1_74 q p)) (Nat.mul (nat_lit 3) ec95076_5935_1_651) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1451 q p l i P (ec95076_5935_1_74 q p) ec95076_5935_1_651 (nat_lit 3) (ec95076_5935_1_1971 q p l i P)

theorem ec95076_5935_1_2002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_98 ec95076_5935_1_938 → @LE.le Real Real.instLE ec95076_5935_1_405 ec95076_5935_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_717 ec95076_5935_1_938) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1453 q p l i P ec95076_5935_1_405 ec95076_5935_1_98 ec95076_5935_1_717 ec95076_5935_1_938 (ec95076_5935_1_1972 q p l i P)

theorem ec95076_5935_1_2007 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 41103477866897391940009983)) ec95076_5935_1_1026) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1026 Bool.false (nat_lit 41103477866897391940009983) (ec95076_5935_1_1989 q p l i P)

theorem ec95076_5935_1_2010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) ec95076_5935_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_593 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1445 q p l i P (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3223299056843315395765993472)) (ec95076_5935_1_1994 q p l i P)

theorem ec95076_5935_1_2011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_5935_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_593 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1444 q p l i P (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3223299056843315395765993472)) (ec95076_5935_1_1994 q p l i P)

theorem ec95076_5935_1_2012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_45 ec95076_5935_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1094 ec95076_5935_1_803) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1796 q p l i P (ec95076_5935_1_1557 q p l i P)

theorem ec95076_5935_1_2014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_389 q p))) ec95076_5935_1_637 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_389 q p) ec95076_5935_1_637 (ec95076_5935_1_1995 q p l i P)

theorem ec95076_5935_1_2016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_121 q p) ec95076_5935_1_672 → @Eq Real (ec95076_5935_1_389 q p) (ec95076_5935_1_121 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_633 ec95076_5935_1_672) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1449 q p l i P (ec95076_5935_1_389 q p) (ec95076_5935_1_121 q p) ec95076_5935_1_633 ec95076_5935_1_672 (ec95076_5935_1_1996 q p l i P)

theorem ec95076_5935_1_2017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_394 q p) ec95076_5935_1_939 → @Eq Real (ec95076_5935_1_394 q p) (ec95076_5935_1_133 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_671 ec95076_5935_1_939) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P (ec95076_5935_1_133 q p) (ec95076_5935_1_394 q p) ec95076_5935_1_671 ec95076_5935_1_939 (ec95076_5935_1_1998 q p l i P)

theorem ec95076_5935_1_2024 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec95076_5935_1_96) (Nat.mul (nat_lit 1048576) ec95076_5935_1_610) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1451 q p l i P ec95076_5935_1_96 ec95076_5935_1_610 (nat_lit 1048576) (ec95076_5935_1_2010 q p l i P)

theorem ec95076_5935_1_2026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_376 ec95076_5935_1_670 → @Eq Real ec95076_5935_1_376 ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_613 ec95076_5935_1_670) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P ec95076_5935_1_96 ec95076_5935_1_376 ec95076_5935_1_613 ec95076_5935_1_670 (ec95076_5935_1_2011 q p l i P)

theorem ec95076_5935_1_2028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_433 q p) ec95076_5935_1_954 → @Eq Real (ec95076_5935_1_433 q p) (ec95076_5935_1_402 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_637 ec95076_5935_1_954) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P (ec95076_5935_1_402 q p) (ec95076_5935_1_433 q p) ec95076_5935_1_637 ec95076_5935_1_954 (ec95076_5935_1_2014 q p l i P)

theorem ec95076_5935_1_2029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_684 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_433 q p) ec95076_5935_1_48) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1154 ec95076_5935_1_874) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1712 q p l i P (ec95076_5935_1_1651 q p l i P)

theorem ec95076_5935_1_2030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_394 q p) (ec95076_5935_1_154 q p l i P))) (Nat.add ec95076_5935_1_936 ec95076_5935_1_757) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1455 q p l i P (ec95076_5935_1_394 q p) (ec95076_5935_1_154 q p l i P) ec95076_5935_1_936 ec95076_5935_1_757 (ec95076_5935_1_1444 q p l i P ec95076_5935_1_527 (ec95076_5935_1_394 q p) (ec95076_5935_1_1384 q p l i P) (ec95076_5935_1_1488 q p l i P)) (ec95076_5935_1_1899 q p l i P)

theorem ec95076_5935_1_2037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add (nat_lit 0) ec95076_5935_1_610) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1448 q p l i P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_5935_1_96 (nat_lit 0) ec95076_5935_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_5935_1_1443 q p l i P)) (ec95076_5935_1_2010 q p l i P)

theorem ec95076_5935_1_2038 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add (nat_lit 0) ec95076_5935_1_610) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2037 q p l i P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec95076_5935_1_2044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_825 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_632 ec95076_5935_1_788) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1772 q p l i P (ec95076_5935_1_1629 q p l i P)

theorem ec95076_5935_1_2047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (ec95076_5935_1_513 q p l i P) ec95076_5935_1_808 → @Eq Real (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_487 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1117 ec95076_5935_1_808) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1447 q p l i P (ec95076_5935_1_487 q p l i P) (ec95076_5935_1_513 q p l i P) ec95076_5935_1_1117 ec95076_5935_1_808 (ec95076_5935_1_2030 q p l i P)

theorem ec95076_5935_1_2053 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 252401043776416797381623806)) ec95076_5935_1_636) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_636 Bool.true (nat_lit 252401043776416797381623806) (ec95076_5935_1_2038 q p l i P)

theorem ec95076_5935_1_2055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_905 q p P) (ec95076_5935_1_864 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_783 ec95076_5935_1_1068) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1608 q p l i P (ec95076_5935_1_1824 q p l i P)

theorem ec95076_5935_1_2056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_783 ec95076_5935_1_1068) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2055 q p l i P (ec95076_5935_1_865 q p P)

theorem ec95076_5935_1_2060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_433 q p) (ec95076_5935_1_402 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_637 ec95076_5935_1_954) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2028 q p l i P (ec95076_5935_1_1445 q p l i P ec95076_5935_1_561 (ec95076_5935_1_433 q p) (ec95076_5935_1_1436 q p l i P) (ec95076_5935_1_1442 q p l i P))

theorem ec95076_5935_1_2063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_5935_1_537 (ec95076_5935_1_74 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_733 ec95076_5935_1_588) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1658 q p l i P (ec95076_5935_1_1786 q p l i P)

theorem ec95076_5935_1_2064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_5935_1_1182) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1182 Bool.false (nat_lit 18446744073709551615) (ec95076_5935_1_2056 q p l i P)

theorem ec95076_5935_1_2066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_537 ec95076_5935_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_878 ec95076_5935_1_820) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1645 q p l i P (ec95076_5935_1_1818 q p l i P)

theorem ec95076_5935_1_2075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p)) (Nat.add ec95076_5935_1_627 ec95076_5935_1_654) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1769 q p l i P (ec95076_5935_1_1717 q p l i P)

theorem ec95076_5935_1_2084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_394 q p) (ec95076_5935_1_133 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_671 ec95076_5935_1_939) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2017 q p l i P (ec95076_5935_1_1445 q p l i P ec95076_5935_1_527 (ec95076_5935_1_394 q p) (ec95076_5935_1_1384 q p l i P) (ec95076_5935_1_1488 q p l i P))

theorem ec95076_5935_1_2086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_5935_1_431 q p) ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_958 ec95076_5935_1_610) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1448 q p l i P (ec95076_5935_1_431 q p) ec95076_5935_1_96 ec95076_5935_1_958 ec95076_5935_1_610 (ec95076_5935_1_1452 q p l i P (ec95076_5935_1_409 q p) ec95076_5935_1_948 (nat_lit 18446744073709551616) (ec95076_5935_1_1444 q p l i P ec95076_5935_1_547 (ec95076_5935_1_409 q p) (ec95076_5935_1_1431 q p l i P) (ec95076_5935_1_1478 q p l i P))) (ec95076_5935_1_2010 q p l i P)

theorem ec95076_5935_1_2088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (Nat.add (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec95076_5935_1_683) ec95076_5935_1_627)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) s → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_639 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1826 q p l i P (ec95076_5935_1_1714 q p l i P)

theorem ec95076_5935_1_2089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (Nat.add (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) (Nat.mul (Nat.succ (nat_lit 4611686018427387903)) (Nat.add (Nat.mul (nat_lit 4) ec95076_5935_1_683) ec95076_5935_1_627)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) s → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_639 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2088 q p l i P (nat_lit 4611686018427387903)

theorem ec95076_5935_1_2090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) s → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_639 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2089 q p l i P (@Eq.refl Bool Bool.true)

theorem ec95076_5935_1_2091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1601978250991949180452208640) ec95076_5935_1_531 (ec95076_5935_1_1383 q p l i P)) (Nat.add ec95076_5935_1_1438 ec95076_5935_1_1461) Bool.true → @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_639 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2090 q p l i P Bool.true

theorem ec95076_5935_1_2094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_45 ec95076_5935_1_260 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1145 ec95076_5935_1_886) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1913 q p l i P (ec95076_5935_1_1619 q p l i P)

theorem ec95076_5935_1_2097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_835 ec95076_5935_1_847) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1805 q p l i P (ec95076_5935_1_1737 q p l i P)

theorem ec95076_5935_1_2102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_5935_1_405 ec95076_5935_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_717 ec95076_5935_1_938) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2002 q p l i P (ec95076_5935_1_1526 q p l i P)

theorem ec95076_5935_1_2110 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1418 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_661 q p) ec95076_5935_1_144) (Nat.add ec95076_5935_1_647 ec95076_5935_1_564) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1747 q p l i P (ec95076_5935_1_1857 q p l i P)

theorem ec95076_5935_1_2111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_48 ec95076_5935_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_680 ec95076_5935_1_897) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1974 q p l i P (ec95076_5935_1_1574 q p l i P)

theorem ec95076_5935_1_2112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_680 ec95076_5935_1_897) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2111 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec95076_5935_1_2113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_5935_1_684 q p) (ec95076_5935_1_154 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_875 ec95076_5935_1_760) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1677 q p l i P (ec95076_5935_1_1898 q p l i P)

theorem ec95076_5935_1_2119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_376 ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_548 ec95076_5935_1_609) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1859 q p l i P (ec95076_5935_1_1764 q p l i P)

theorem ec95076_5935_1_2123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 83415881553409413054726143)) ec95076_5935_1_1081) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1081 Bool.false (nat_lit 83415881553409413054726143) (ec95076_5935_1_2112 q p l i P)

theorem ec95076_5935_1_2126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_389 q p) (ec95076_5935_1_121 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_559 ec95076_5935_1_619) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1839 q p l i P (ec95076_5935_1_1814 q p l i P)

theorem ec95076_5935_1_2153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_641 P) ec95076_5935_1_414) (Nat.add ec95076_5935_1_863 ec95076_5935_1_718) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1736 q p l i P (ec95076_5935_1_1973 q p l i P)

theorem ec95076_5935_1_2166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_825 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_699 ec95076_5935_1_848) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1959 q p l i P (ec95076_5935_1_1801 q p l i P)

theorem ec95076_5935_1_2167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_905 q p P) (ec95076_5935_1_864 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_846 ec95076_5935_1_1122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1774 q p l i P (ec95076_5935_1_1983 q p l i P)

theorem ec95076_5935_1_2168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_846 ec95076_5935_1_1122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2167 q p l i P (ec95076_5935_1_865 q p P)

theorem ec95076_5935_1_2173 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_5935_1_1209) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1209 Bool.false (nat_lit 18446744073709551615) (ec95076_5935_1_2168 q p l i P)

theorem ec95076_5935_1_2178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_768 ec95076_5935_1_989) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1635 q p l i P (ec95076_5935_1_2075 q p l i P)

theorem ec95076_5935_1_2179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_5935_1_537 (ec95076_5935_1_74 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_816 ec95076_5935_1_651) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1843 q p l i P (ec95076_5935_1_1971 q p l i P)

theorem ec95076_5935_1_2191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_494 q p l i P) (ec95076_5935_1_678 q p)) (Nat.add ec95076_5935_1_695 ec95076_5935_1_724) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1957 q p l i P (ec95076_5935_1_1918 q p l i P)

theorem ec95076_5935_1_2194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (Nat.add (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec95076_5935_1_789) (ec95076_5935_1_597 ec95076_5935_1_233))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) Bool.true → @LT.lt Real Real.instLT (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1992 q p l i P (ec95076_5935_1_1893 q p l i P)

theorem ec95076_5935_1_2195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (Nat.add (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) (Nat.add (Nat.mul (nat_lit 2) ec95076_5935_1_789) (ec95076_5935_1_597 ec95076_5935_1_233))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) Bool.true → @LT.lt Real Real.instLT (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2194 q p l i P (nat_lit 18446744073709551615)

theorem ec95076_5935_1_2196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3223299056843315395765993472) ec95076_5935_1_593 (ec95076_5935_1_1441 q p l i P)) (Nat.add ec95076_5935_1_1464 ec95076_5935_1_1473) Bool.true → @LT.lt Real Real.instLT (ec95076_5935_1_661 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_622 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2195 q p l i P (@Eq.refl Bool Bool.true)

theorem ec95076_5935_1_2201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_487 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1117 ec95076_5935_1_808) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2047 q p l i P (ec95076_5935_1_1846 q p l i P)

theorem ec95076_5935_1_2203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_1443 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_622 P) ec95076_5935_1_144) (Nat.add ec95076_5935_1_775 ec95076_5935_1_635) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1894 q p l i P (ec95076_5935_1_2024 q p l i P)

theorem ec95076_5935_1_2205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_5935_1_692 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_5935_1_661 q p) ec95076_5935_1_144) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_744 ec95076_5935_1_979) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1715 q p l i P (ec95076_5935_1_2110 q p l i P)

theorem ec95076_5935_1_2209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_5935_1_376 ec95076_5935_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_613 ec95076_5935_1_670) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2026 q p l i P (ec95076_5935_1_1951 q p l i P)

theorem ec95076_5935_1_2216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_389 q p) (ec95076_5935_1_121 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_633 ec95076_5935_1_672) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2016 q p l i P (ec95076_5935_1_1999 q p l i P)

theorem ec95076_5935_1_2241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_5935_1_513 q p l i P) (ec95076_5935_1_876 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_807 ec95076_5935_1_1070) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1878 q p l i P (ec95076_5935_1_2153 q p l i P)

theorem ec95076_5935_1_2245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_955 q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_835 ec95076_5935_1_1028) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1816 q p l i P (ec95076_5935_1_2191 q p l i P)

theorem ec95076_5935_1_2247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_5935_1_668 P) (ec95076_5935_1_726 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_872 ec95076_5935_1_1018) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1760 q p l i P (ec95076_5935_1_2203 q p l i P)

theorem ec95076_5935_1_2315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P

theorem ec95076_5935_1_2317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_138 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_702 q p l i P

theorem ec95076_5935_1_2321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l_1 : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) l_1 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add k l_1) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P

theorem ec95076_5935_1_2322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_703 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_5935_1_703 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_720 q p l i P

theorem ec95076_5935_1_2327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_5935_1_138 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_711 q p l i P

theorem ec95076_5935_1_2328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P

theorem ec95076_5935_1_2333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P)) → @LT.lt Real Real.instLT (ec95076_5935_1_812 q p l i P) (ec95076_5935_1_905 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P) h

/-! ### The degree-zero controller -/

/-- The support estimate used for controller entries. -/
def ctrl (p : Params q) (P : Plane) := p.B ^ 6000 * (|P 0| + max (-P 1) 0)

/-- A controller momentum in this zone gives negligible horizontal perturbation. -/
def ctrlZone (p : Params q) : Set Plane :=
  {P | ctrl p P < p.B ^ 4}

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

/-! ### Changing the sites and scale -/

namespace Price

variable (p : Price K S)

instance instNonempty : Nonempty (Price K S) := ⟨0⟩

/-! ### Pointwise topology -/

end Price

/-! ### Main interface -/

/-! ### High-level API -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X : Type} [Field K]

instance instTopologicalSpaceRates : TopologicalSpace (Rates K S) := by unfold Rates; infer_instance

def Rates.width (p : Rates K S) {I : Type} [Finite I] (g : I → S) : ℝ :=
  p (Raw.label K g (Fin 2)).obj

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Normalization
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Point.instCompactSpaceOfFiniteOfNonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Point.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalization

The pointwise price topology at fixed positive width is exactly the
spectrum topology.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def Point.atWidth {K S : Type} [Field K] (φ : Point K S) (w : ℝ)
    (x : Obj K S) : ℝ :=
  w * Real.logb 2 (φ x)

class WidthScale : Prop where
  of_point {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) ∧
      φ.atWidth w (Raw.label K id (Fin 2)).obj = w

  collapsed {K S : Type} [Field K] [Finite S]
    (p : Rates K S) (h : p.width id ≤ 0) :
    ∀ x, p x = 0

  homeo (K S : Type) [Field K] [Finite S] [Nontrivial S]
    {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x

  rho {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) :
    IsPoint p.ρ ↔ p.width id = 1

  ordinary {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (h : ¬ NumberField K)
    (φ : Point K S) :
    ∃ p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  notNF (K : Type) [RCLike K] : ¬ NumberField K

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Schanuel_TensorPrice_Labels
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunPointForallObjReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunRatesForallObjReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

section

variable [Finite I] [Finite J] [Finite X] [Finite Y]

namespace Raw
variable (K)

lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]

end Raw
end

namespace Price

variable [Finite I] [Finite J] [Finite X] (p : Price K S)

lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]

end Price

/-! ### Shared selection -/

/-! ### The power unit and comparison -/

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

/-! ### Sharp shared-label summation -/

/-! ### Wire laws in the complex case -/
open WireGeometry

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Comparison
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Point.instCompactSpaceOfFiniteOfNonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Point.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral comparison and uniform approximation
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- Proposition 3.1: compactness, strict comparison, and equality
of all possible joint evaluations after scalar extension. -/
class Spectral : Prop where
  compact (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    CompactSpace (Point K S)

  strict {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n)

  extension {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_PriceLaws
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interfaces for rates

* `PriceCorrespondence` ordinary spectra identification. In particular
  outside number fields: the dual ticket formalism of TensorPrice gives
  exactly rates.
* `PriceHull` joint convexity & CAT hull on TensorPrice prices.
* `LabelCopyBound` copying on TensorPrice prices (infinite fields).
* `Recession` dilation limits on a flat.
* `RankLine` existence of the line for TensorPrice prices.

These don't depend on knowing existence of flat prices above dimension 1.
(This matters for one application.)

Also:

* `ProfileSpan` identifies with an earlier plane convention.
* `Planar` existence of floor price.

For more API on TensorPrice prices also try TensorPrice.Labels onwards. In
particular, if trying *not* to invoke existence of the plane, don't
use TensorPrice.Laws (which includes the plane);
e.g., TensorPrice.AsymptoticOrder.of_prices instead of Laws.compare.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- CAT(0) geometry. -/
class PriceHull : Prop where
  hull {K S : Type} [Field K] (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K T) (f : S → T),
      q.d = dist ∧ q.pull f = p

  joint {K S T : Type} [Field K] (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i))
    (hg : ∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) :
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

/-- Copy cost. -/
class LabelCopyBound : Prop where
  copy {K S X J A B : Type} [Field K] [Infinite K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Finite B] [Nonempty A]
    (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)
    (L : Layout S X) (t : J → X → K) (a : A → S) (b : B → S)
    (read : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J

open Filter Topology

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_BaseChange
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From finite prices to all placements

In particular, for ordinary prices, we can work directly in the
TensorPrice API by first extending the field beyond number fields.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F S T : Type} [Field K] [Field F]

instance instT2SpaceRates : T2Space (Rates K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsRates p})

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Crossing
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunPointForallObjReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunRatesForallObjReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Crossing for tensor prices

Generalize the complex crossing decomposition in `Tensor.WireGeometry` to an arbitrary field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open Filter Topology

variable (K : Type) [Field K]

variable {X Y R R' : Type}

variable {K}

/-! ## The shifted decomposition -/

variable (K)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! ## A charge calculus (compare TP) -/

variable {K}
  {S : Type}
  (P : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)

def Charge [Finite X] (L : Layout S X) (T : X → K) (p : ℝ) : Prop :=
  P (Raw.of L T).obj ≤ p

section Cut

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

@[expose] def cost (x y z w p p' : S) (t u v : ℝ) :=
  t * (P.d x p + P.d y p') + u * (P.d z p + P.d w p') + v * P.d p p'

end Cut

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Placement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instT2SpaceRates _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites and distances

Ordinary spectral functionals; prose of §3 and transport / width estimates.
Compare TensorPrice.Labels and also Tensor.Flat.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

def Rates.ρ (p : Rates K S) (x : Obj K S) : ℝ :=
  if x = 0 then 0 else 2 ^ p x

/-- Tensor with a list of leg positions, in coordinates. -/
abbrev deployed [Finite I]
    (A : I → Type) [∀ i, Finite (A i)] (t : (∀ i, A i) → K)
    (f : I → S) : Obj K S :=
  (Raw.of (Layout.pi (fun i => Layout.atom (f i) (A i))) t).obj

/-- Restriction content; besides the cost estimates. -/
structure Wiring (K S : Type) [Field K] : Prop where
  tree {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b)
    (X : Type) [Finite X] [Nonempty X] :
    (∏ j, (Raw.edge K (a j) (b j) X).obj).Res (Raw.label K f X).obj

  pair {I : Type} [Finite I] (f : I → S) (i j : I)
    (X : Type) [Finite X] [Nonempty X] :
    (Raw.label K f X).obj.Res (Raw.edge K (f i) (f j) X).obj

  join (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    ((Raw.edge K a b X).obj * (Raw.edge K b c X).obj).Res
      (Raw.edge K a c X).obj

  moveIndex {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
    (x a * (Raw.edge K a b Y).obj).Res (x b)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Wiring
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Explicit wiring

Spell out the restrictions via equating labels, not just existence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

/-- Restriction with specified tensor of matrix entries. -/
def Wiring.Couples (x y : Raw K S) (k : x.X × y.X → K) : Prop :=
  (x.lay.prod y.lay).Pure k ∧ ∀ o, y.val o = ∑ᶠ i, x.val i * k (i,o)

class ExplicitWiring : Prop where
  tree {K S I J X : Type} [Field K] [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Wiring.Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X))
      (Raw.label K f X)
      (fun p => if ∀ s, Wiring.Vertex f a b d p s then 1 else 0)
  contract {K S X Y : Type} [Field K] [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := Raw.of (L.prod (Layout.atom s Y)) t
    Wiring.Couples ((x a).prod (Raw.edge K a b Y)) (x b)
      (fun p =>
        let i : X × Y := p.1.1
        let w : Y × Y := p.1.2
        let o : X × Y := p.2
        if (i.1, i.2, w.2) = (o.1, w.1, o.2) then 1 else 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Restriction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions by wiring

Compare WireGeometry.Crossing, TensorPrice.relay,
OAI/LinearAlgebra/SpectralBooks/RawPriceTransport. Here we prove
also the explicit statements about the local maps equating labels,
and producing diagonals this way from a tree (even allowing non-trees).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

namespace Wiring

lemma Couples.res {x y : Raw K S} {k : x.X × y.X → K}
    (h : Couples x y k) : x.obj.Res y.obj := by
  rw [Obj.res_obj]
  exact ⟨k,h⟩

lemma couple_tree [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X)) (Raw.label K f X)
      (fun p => if ∀ s, Vertex f a b d p s then 1 else 0) := by
  refine ⟨pure_all _ _ ?_, ?_⟩
  · rintro s p q e ⟨x,l,w,u,v⟩
    exact ⟨x,l,fun i hi => by subst s; exact (e.2 i rfl).symm.trans (w i rfl),
      fun j hj => by subst s; exact ((e.1 j).1 rfl).symm.trans (u j rfl),
      fun j hj => by subst s; exact ((e.1 j).2 rfl).symm.trans (v j rfl)⟩
  intro (o : I → X)
  change (shared I X K) o =
    ∑ᶠ e : J → X × X, (∏ j, wire X K (e j)) *
      if ∀ s, Vertex f a b d (e,o) s then 1 else 0

  obtain ⟨r,hr⟩ : ∃ r : X, (∀ i j, o i = o j) → ∀ i, o i = r := by
    cases isEmpty_or_nonempty I
    · exact ⟨d,fun _ i => isEmptyElim i⟩
    · exact ⟨o Classical.ofNonempty, fun g i => g _ _⟩
  let v s := if Linked f a b s then r else d
  let g (j : J) := (v (a j), v (b j))
  have iff (e : J → X × X) :
      ((∀ j, (e j).1 = (e j).2) ∧ (∀ s, Vertex f a b d (e,o) s)) ↔
      (∀ i j, o i = o j) ∧ e = g := by
    constructor
    · rintro ⟨E,V⟩
      choose u L o' a' b' using V
      have A (j) : (e j).1 = u (a j) := a' _ _ rfl
      have B (j) : (e j).2 = u (b j) := b' _ _ rfl
      have O (i) : o i = u (f i) := o' _ _ rfl
      have eq (j) : u (a j) = u (b j) := by rw [← A,← B,E]
      have iso (x : X) (j) :
          a j ∈ {s | u s = x} ↔ b j ∈ {s | u s = x} := by simp only [Set.mem_ofPred_eq,eq]
      have R (i j) : o i = o j := (O i).trans ((h _ (iso (o j)) i j).mpr (O j).symm)

      have uq (s) : u s = v s := by
        unfold v
        split_ifs with l
        · exact l _ (fun i => (O i).symm.trans (hr R i)) (iso r)
        exact L s l
      exact ⟨R,funext fun j => Prod.ext ((A j).trans (uq _)) ((B j).trans (uq _))⟩
    · rintro ⟨R,rfl⟩
      refine ⟨fun j => if_congr ?_ rfl rfl, fun s =>
        ⟨v s,fun h => ite_eq_right h,?_,fun _ h => congrArg v h,fun _ h => congrArg v h⟩⟩
      · exact ⟨fun ha c i k => (k j).mp (ha c i k),fun hb c i k => (k j).mpr (hb c i k)⟩
      · rintro i rfl
        exact (hr R i).trans (ite_eq_left (show Linked f a b (f i) from fun _ hf _ => hf i)).symm
  let := Fintype.ofFinite X
  simp only [finsum_eq_sum_of_fintype, wire, Finset.prod_boole, Finset.mem_univ,
    forall_const, ite_mul, one_mul, zero_mul, ← ite_and, iff]
  simp [shared, and_comm (a := ∀ i j, o i = o j), ite_and]

end Wiring

theorem explicitWiring : ExplicitWiring where
  tree := Wiring.couple_tree
  contract {K S X Y} _ _ _ L t a b := by
    refine ⟨Layout.pure_eq (M := L.prod (.wire a b Y)) ?_ ?_, ?_⟩
    · exact fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩
    · exact fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩

    rintro ⟨x,y⟩
    change t (x,y) = ∑ᶠ p : (X × Y) × (Y × Y),
      t p.1 * wire Y K p.2 *
        if (p.1.1,p.1.2,p.2.2) = (x,p.2.1,y) then 1 else 0
    rw [finsum_eq_single _ ((x,y),(y,y))]
    · simp [wire]
    · rintro ⟨⟨_,_⟩,u,v⟩ h
      simp only [Prod.mk.injEq, wire]
      split_ifs with e g
      · obtain ⟨rfl,rfl,rfl⟩ := g
        subst_vars; contradiction
      all_goals simp

lemma wiring : Wiring K S := by
  let := explicitWiring
  have move {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (t : X × Y → K) (a b : S) :
      let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
      (x a * (Raw.edge K a b Y).obj).Res (x b) := by
    simpa only [Raw.prod_obj] using (ExplicitWiring.contract L t a b).res
  refine ⟨?_,?_,fun a b c X _ _ => move (.atom a X) (wire X K) b c,@move⟩
  · intros I J _ _ f a b h X _ _
    rw [← Raw.pi_obj]
    exact (ExplicitWiring.tree f a b h (Classical.ofNonempty : X)).res
  · intros I _ f i j X _ _
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨b,rfl⟩
    cases b
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Distance
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices of placements

Building especially on TensorPrice.Labels. Passing through a TensorPrice
price on a larger field gives all its cost laws on arbitrary rates.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Classical
variable {K F S T I J X : Type} [Field K] [Field F]

namespace PlacementMetric

variable (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)

lemma d_self (a : S) : p.d a a = 0 := by
  apply p.pure_cost
  exact Layout.At.pure (s := a) (fun _ _ e =>
    congrArg (wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl)))

lemma triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  (p.res (wiring.join a b c (Fin 2))).trans (p.mul_le _ _)

@[implicit_reducible] def pseudo : PseudoMetricSpace S where
  dist := p.d
  dist_self := d_self p
  dist_comm := p.d_symm
  dist_triangle := triangle p

end PlacementMetric

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_NoFork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# No fork from crossing

A discrete random walk argument.

Work with prices on finite sets. We have both

* stretch: ability to insert intermediate points
  (and even with joint convexity), and
* the metric crossing inequality.

Then intermediate points are necessarily unique (up to d=0).
Thus stretch yields joint convexity even for
existing intermediate points, giving geometry as in Hinge.

For uniqueness:

* Consider z,w on xy, not necessarily at the same fraction;
  paths xy can be different through z and w.
* If we can advance z by h to z' and w by h to w' toward y, claim

          2 d(z,w) ≤ d(z',w) + d(z,w').

  Indeed apply crossing between xy and zw, rates t and 1;
  shift bonds by δ=2tc (subleading to t²).
  Route with centers z,z' or w,w' depending on branch.
  Taking t large gives

          d(z,w) ≤ max {d(z',w)+hc, d(z,w')−hc}.

  But c was arbitrary.
* Thus also

          2 d(z,w)^2 ≤ d(z',w)^2 + d(z,w')^2.

* If z,w have i,j steps left respectively (distances ih,jh
  to y), this gives

          d(z,w)^2 ≤ h²((i−j)^2 + i+j)

  by induction (RHS harmonic in interior). At i=j can let h
  go to zero, so d=0 as required.

Port/adaptation notice: includes modifications of
Schanuel.Cube.Geodesic and TensorPrice.Labels.
Also compare unbalanced shifts in WireGeometry.Crossing.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice
variable {K S T : Type} [Field K]

section

variable [Finite S]

def Arm (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (x y z : S) (a : ℝ) : Prop :=
  p.d x z + a = p.d x y ∧ p.d z y = a

end

open Set

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Convexity
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spatial results

Passage between `Rates` and TensorPrice prices with optional modularity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice
open Filter Topology
open scoped Classical

variable {K F S T I : Type} [Field K] [Field F]

def back (σ : K →+* F) (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S) : Rates K S :=
  ⟨fun x => p (Obj.base σ x), (Full.rates p).base σ⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_CopyLaw
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instT2SpaceRates _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copy cost, triangle, and dilations

Corollary 4.1, Lemma 4.3, and the prose on translations/dilations.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- Corollary 4.1, allowing repeated sites.
In the entropy display we sum also the mass-zero terms,
using Lean's real log and our real-price convention. -/
def CopyLaw : Prop :=
  ∀ {K S X J A : Type} [Field K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K) (a : A → S),
    (∀ i, Reads L t (a i)) →
    let h := p (Raw.of L (∑ j, t j)).obj
    (∀ {B : Type} [Finite B] (b : B → S),
      p (stamp L t b).obj ≤ h + (p.width (Sum.elim a b) - p.width a) * bits J) ∧
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 < w j → t j ≠ 0) →
      ∑ j, w j = 1 →
      p.width a * (-(∑ j, w j * Real.logb 2 (w j))) +
        ∑ j, w j * p (Raw.of L (t j)).obj ≤ h)

open Filter Topology

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Copy_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunPointForallObjReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunRatesForallObjReal _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic price bounds

For upper bounds, the log price of the zero tensor is treated as minus infinity.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

/-! ## Testing log-price bounds -/

section
variable {K E X : Type} [Field K]

/-- Tensor as priced object. -/
abbrev lot [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

/-- Log price ≤ c. -/
def Fits (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

/-- Binary-selector width. -/
abbrev wid (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Copy_Estimates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunPointForallObjReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.instCoeFunRatesForallObjReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price bounds for sums and products
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S}
  {p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S}
  {x y : Obj K S}
  {c d : ℝ}

section lot
variable [Finite X]

@[simp]
lemma lot_zero {L : Layout S X} {t : X → K} : lot L t = 0 ↔ t = 0 := Raw.obj_zero

end lot

/-! ## Width and distance -/

/-! ## Sums and products -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Copy_Mask
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S X I : Type} [Field K]

-- A price for a zero-one mask
def PriceBound [Finite X] (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (L : Layout S X) (P : X → Prop) (c : ℝ) : Prop :=
  Fits p (lot L (fun x => if P x then (1 : K) else 0)) c

-- local-exponential separability with a size bound
def Tally (L : Layout S X) (f : X → ℤ) (r : ℕ) : Prop :=
  (∀ K : Type, ∀ [Field K], ∀ z : K, z ≠ 0 → L.Pure (fun x => z ^ (f x))) ∧
  ∀ x, |f x| ≤ r

/-! ## The test -/

variable {A B J : Type}
abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_Entropy
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Entropy of readable labels

As in 4.1, copy the label and invoke directness in a type class of words.
Here we obtain power superadditivity by summing across all type classes;
entropy then by convexity.

Word argument modified/adapted from the ones for full labels:
`Tensor.Flat.Profile`, `Schanuel.ThermalPrice.Words`.

-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

namespace Reader

open Real

variable {K S A X J : Type} [Field K] [Finite X] [Fintype J] [Nonempty J]
  [Finite A] [Nonempty A]

abbrev obj (L : Layout S X) (u : X → K) : Obj K S := (Raw.of L u).obj

end Reader

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_TensorRate_FlatLaw
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Flat diagonal theorem

Supply the inputs for the SpectralBooks proof.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open OAI.LinearAlgebra.SpectralBooks
open scoped Classical

namespace Rates

variable {K S I E : Type} [Field K]

/-- Evaluate via a map f (fixed through the application of flatDiagonalLaw). -/
def wid (p : Rates K S) (f : E → S) (s : Finset E) : ℝ :=
  p.width (fun i : s => f i)

end Rates

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end


