-- Prove2me | Definitions.hex_5f.hex_e2.Def_OAIQ844VE234
-- name    : OAIQ844VE234
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:49:54.791755+00:00
-- url     : https://prove2.me/theorems/5fe26979-a09c-5faa-8fa8-566850310e6b
-- title:
--   Definitions bundle OAIQ844VE234 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 651 declarations of OpenAI's Lean: 313 definitions and 338 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1021`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1028`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1034`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1052`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1055`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1093`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_521`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_523`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_544`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_562`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_564`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_581`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_601` and 273 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE221` and `OAIQ844VE222` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE247`, `OAIQ844VE249` and `OAIQ844VE250`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_02.hex_fb.Def_OAIQ844VE221
import Definitions.hex_3f.hex_a1.Def_OAIQ844VE222

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_500 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_521 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_523 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_532 :
    Nat :=
  ec70422_1646_1_521 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_544 :
    Nat :=
  ec70422_1646_1_523 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_562 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_564 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1646_1_544

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_565 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_5

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_571 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1646_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_581 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_5

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_601 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_612 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_616 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2191520320)) ec70422_1646_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_620 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_624 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_640 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1646_1_624

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_641 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_620

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_647 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_650 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_662 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_668 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_682 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_691 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_698 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_703 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_715 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_716 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_724 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_698

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_737 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_357

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_742 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1646_1_715

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_746 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_357

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_759 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_378

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_764 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_378

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_782 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_793 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_817 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_427

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_819 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_427

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_820 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1646_1_782

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_827 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1646_1_819

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_835 :
    Nat :=
  Nat.mul (nat_lit 6) ec70422_1646_1_817

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_836 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_441

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_838 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_441

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_840 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_457

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_842 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_457

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_847 :
    Nat :=
  ec70422_1646_1_523 ec70422_1646_1_487

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_848 :
    Nat :=
  ec70422_1646_1_521 ec70422_1646_1_487

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_885 :
    Nat :=
  Nat.add ec70422_1646_1_564 ec70422_1646_1_641

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_903 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 35651532)) ec70422_1646_1_885

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_908 :
    Nat :=
  Nat.add ec70422_1646_1_682 ec70422_1646_1_612

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_914 :
    Nat :=
  Nat.add ec70422_1646_1_647 ec70422_1646_1_662

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_918 :
    Nat :=
  ec70422_1646_1_25 ec70422_1646_1_908

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_920 :
    Nat :=
  Nat.add ec70422_1646_1_624 ec70422_1646_1_703

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_923 :
    Nat :=
  Nat.add ec70422_1646_1_746 ec70422_1646_1_581

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_927 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_914

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_934 :
    Nat :=
  Nat.add ec70422_1646_1_759 ec70422_1646_1_571

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_945 :
    Nat :=
  ec70422_1646_1_25 ec70422_1646_1_920

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_947 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_923

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_954 :
    Nat :=
  Nat.add ec70422_1646_1_640 ec70422_1646_1_742

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_959 :
    Nat :=
  Nat.add ec70422_1646_1_601 ec70422_1646_1_817

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_963 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4194297)) ec70422_1646_1_954

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_971 :
    Nat :=
  ec70422_1646_1_25 ec70422_1646_1_959

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_973 :
    Nat :=
  Nat.add ec70422_1646_1_847 ec70422_1646_1_565

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_975 :
    Nat :=
  Nat.add ec70422_1646_1_724 ec70422_1646_1_716

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_982 :
    Nat :=
  Nat.add ec70422_1646_1_836 ec70422_1646_1_650

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_985 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_973

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_990 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_982

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1003 :
    Nat :=
  Nat.add ec70422_1646_1_764 ec70422_1646_1_737

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1007 :
    Nat :=
  Nat.add ec70422_1646_1_668 ec70422_1646_1_848

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1009 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_1003

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1011 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_1007

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1017 :
    Nat :=
  Nat.add ec70422_1646_1_827 ec70422_1646_1_793

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1021 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16777215)) ec70422_1646_1_1017

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1027 :
    Nat :=
  Nat.add ec70422_1646_1_842 ec70422_1646_1_835

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1028 :
    Nat :=
  Nat.add ec70422_1646_1_840 ec70422_1646_1_838

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1034 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_1028

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1035 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_1027

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1039 :
    Nat :=
  Nat.add ec70422_1646_1_927 ec70422_1646_1_616

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1052 :
    Nat :=
  Nat.add ec70422_1646_1_975 ec70422_1646_1_691

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1055 :
    Nat :=
  Nat.add ec70422_1646_1_820 ec70422_1646_1_934

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1056 :
    Nat :=
  ec70422_1646_1_25 ec70422_1646_1_1052

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1058 :
    Nat :=
  ec70422_1646_1_21 ec70422_1646_1_1055

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1093 :
    Nat :=
  Nat.add ec70422_1646_1_945 ec70422_1646_1_963

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1095 :
    Nat :=
  Nat.add ec70422_1646_1_903 ec70422_1646_1_1009

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1106 :
    Nat :=
  Nat.add ec70422_1646_1_990 ec70422_1646_1_1011

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1124 :
    Nat :=
  Nat.add ec70422_1646_1_985 ec70422_1646_1_1035

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1129 :
    Nat :=
  Nat.add ec70422_1646_1_918 ec70422_1646_1_1056

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1132 :
    Nat :=
  Nat.add ec70422_1646_1_947 ec70422_1646_1_1058

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1133 :
    Nat :=
  Nat.add ec70422_1646_1_1021 ec70422_1646_1_1034

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1158 :
    Nat :=
  Nat.add ec70422_1646_1_1039 ec70422_1646_1_1095

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1161 :
    Nat :=
  Nat.add ec70422_1646_1_971 ec70422_1646_1_1132

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1185 :
    Nat :=
  Nat.add ec70422_1646_1_1106 ec70422_1646_1_1133

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1205 :
    Nat :=
  Nat.add ec70422_1646_1_1124 ec70422_1646_1_1129

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1229 :
    Nat :=
  Nat.add ec70422_1646_1_1093 ec70422_1646_1_1161

omit [Fintype I] in
theorem ec70422_1646_1_1230 :
    ∀ (n K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 d) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1231 :
    ∀ (n K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) d t :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1232 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1234 :
    ∀ (n K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 d) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1235 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add k l) Bool.true :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1236 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add k l) Bool.false :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1237 :
    ∀ (n K : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1238 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add k l) Bool.false :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1239 :
    ∀ (n K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1240 :
    ∀ (n K x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1241 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add k l) Bool.false :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1233 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1242 :
    ∀ (n K x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1233 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1283 :
    Nat :=
  Nat.add ec70422_1646_1_1158 ec70422_1646_1_1185

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1286 :
    Nat :=
  Nat.add ec70422_1646_1_1205 ec70422_1646_1_1229

omit [Fintype I] in
theorem ec70422_1646_1_1288 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_346 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70422_1646_1_61 ec70422_1646_1_535 (Nat.add ec70422_1646_1_259 ec70422_1646_1_355) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_346 (nat_lit 0) (ec70422_1646_1_95 ec70422_1646_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1646_1_631) (ec70422_1646_1_630 ec70422_1646_1_32 ec70422_1646_1_346 ec70422_1646_1_254 ec70422_1646_1_633) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_631 ec70422_1646_1_259 ec70422_1646_1_355 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_631 ec70422_1646_1_169 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_631 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1646_1_631) (ec70422_1646_1_635 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1646_1_1014) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1646_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70422_1646_1_89) ec70422_1646_1_346 ec70422_1646_1_194 ec70422_1646_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_631 ec70422_1646_1_89 ec70422_1646_1_100 (nat_lit 10) (ec70422_1646_1_630 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_1646_1_1014)) (ec70422_1646_1_635 ec70422_1646_1_32 ec70422_1646_1_346 ec70422_1646_1_254 ec70422_1646_1_633) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70422_1646_1_346 ec70422_1646_1_89 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec70422_1646_1_1289 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_346 n ec70422_1646_1_1288 hn

omit [Fintype I] in
theorem ec70422_1646_1_1295 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_527 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_385 n) (ec70422_1646_1_527 n) ((ec70422_1646_1_376 n).1 ((ec70422_1646_1_257 n).1 (ec70422_1646_1_1289 n hn))) (ec70422_1646_1_1046 n)

omit [Fintype I] in
theorem ec70422_1646_1_1299 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_487 (ec70422_1646_1_1204 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_487 (ec70422_1646_1_87 K) (ec70422_1646_1_1204 n K) (ec70422_1646_1_1232 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1308 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_457 (ec70422_1646_1_1176 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_457 (ec70422_1646_1_370 n) (ec70422_1646_1_1176 n K) (ec70422_1646_1_1299 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1317 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_441 (ec70422_1646_1_1165 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_441 (ec70422_1646_1_399 n) (ec70422_1646_1_1165 n K) (ec70422_1646_1_1308 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1323 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_427 (ec70422_1646_1_1160 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_427 (ec70422_1646_1_12 n) (ec70422_1646_1_1160 n K) (ec70422_1646_1_1317 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1324 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (ec70422_1646_1_12 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 ec70422_1646_1_427) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K ec70422_1646_1_427 (ec70422_1646_1_12 n) (ec70422_1646_1_1160 n K) (ec70422_1646_1_1317 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1332 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_398 (ec70422_1646_1_1149 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_398 (ec70422_1646_1_375 n) (ec70422_1646_1_1149 n K) (ec70422_1646_1_1323 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1338 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_378 (ec70422_1646_1_1137 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_378 (ec70422_1646_1_340 n) (ec70422_1646_1_1137 n K) (ec70422_1646_1_1332 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1345 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_357 (ec70422_1646_1_1104 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_357 (ec70422_1646_1_391 n) (ec70422_1646_1_1104 n K) (ec70422_1646_1_1338 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1351 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_337 (ec70422_1646_1_1094 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_337 ec70422_1646_1_44 (ec70422_1646_1_1094 n K) (ec70422_1646_1_1345 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1357 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_309 (ec70422_1646_1_1083 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_309 ec70422_1646_1_46 (ec70422_1646_1_1083 n K) (ec70422_1646_1_1351 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1364 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_285 (ec70422_1646_1_1059 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_285 ec70422_1646_1_43 (ec70422_1646_1_1059 n K) (ec70422_1646_1_1357 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1370 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) ec70422_1646_1_390 ec70422_1646_1_612 → @Eq.{1} Real ec70422_1646_1_390 ec70422_1646_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_682 ec70422_1646_1_612) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1236 n K ec70422_1646_1_43 ec70422_1646_1_390 ec70422_1646_1_682 ec70422_1646_1_612 (ec70422_1646_1_1230 n K ec70422_1646_1_285 ec70422_1646_1_43 (ec70422_1646_1_1059 n K) (ec70422_1646_1_1357 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1372 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_204 (ec70422_1646_1_1026 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_204 (ec70422_1646_1_353 K) (ec70422_1646_1_1026 n K) (ec70422_1646_1_1364 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1373 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (ec70422_1646_1_353 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 ec70422_1646_1_204) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K ec70422_1646_1_204 (ec70422_1646_1_353 K) (ec70422_1646_1_1026 n K) (ec70422_1646_1_1364 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1374 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_353 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 ec70422_1646_1_204) :=
  fun (n K : Real) ↦ ec70422_1646_1_1230 n K ec70422_1646_1_204 (ec70422_1646_1_353 K) (ec70422_1646_1_1026 n K) (ec70422_1646_1_1364 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1396 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_161 (ec70422_1646_1_878 K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_161 (ec70422_1646_1_559 n) (ec70422_1646_1_878 K) (ec70422_1646_1_1372 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1397 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_559 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 ec70422_1646_1_161) :=
  fun (n K : Real) ↦ ec70422_1646_1_1230 n K ec70422_1646_1_161 (ec70422_1646_1_559 n) (ec70422_1646_1_878 K) (ec70422_1646_1_1372 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1398 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (ec70422_1646_1_559 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 ec70422_1646_1_161) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K ec70422_1646_1_161 (ec70422_1646_1_559 n) (ec70422_1646_1_878 K) (ec70422_1646_1_1372 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1400 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (ec70422_1646_1_87 K) ec70422_1646_1_848 → @Eq.{1} Real (ec70422_1646_1_353 K) (ec70422_1646_1_87 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_668 ec70422_1646_1_848) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1241 n K (ec70422_1646_1_353 K) (ec70422_1646_1_87 K) ec70422_1646_1_668 ec70422_1646_1_848 (ec70422_1646_1_1374 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1413 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_375 n) (ec70422_1646_1_76 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_827 ec70422_1646_1_793) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1236 n K (ec70422_1646_1_76 n) (ec70422_1646_1_375 n) ec70422_1646_1_827 ec70422_1646_1_793 (ec70422_1646_1_1240 n K (ec70422_1646_1_12 n) ec70422_1646_1_819 (nat_lit 64) (ec70422_1646_1_1230 n K ec70422_1646_1_427 (ec70422_1646_1_12 n) (ec70422_1646_1_1160 n K) (ec70422_1646_1_1317 n K))) (ec70422_1646_1_1234 n K ec70422_1646_1_398 (ec70422_1646_1_375 n) (ec70422_1646_1_1149 n K) (ec70422_1646_1_1323 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1414 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_827 ec70422_1646_1_793) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1413 n K (ec70422_1646_1_263 n)

omit [Fintype I] in
theorem ec70422_1646_1_1415 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_110 (ec70422_1646_1_680 K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_110 ec70422_1646_1_388 (ec70422_1646_1_680 K) (ec70422_1646_1_1396 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1416 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 ec70422_1646_1_110) :=
  fun (n K : Real) ↦ ec70422_1646_1_1230 n K ec70422_1646_1_110 ec70422_1646_1_388 (ec70422_1646_1_680 K) (ec70422_1646_1_1396 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1417 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) ec70422_1646_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 ec70422_1646_1_110) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K ec70422_1646_1_110 ec70422_1646_1_388 (ec70422_1646_1_680 K) (ec70422_1646_1_1396 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1420 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (ec70422_1646_1_353 K) ec70422_1646_1_662 → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_559 n) (ec70422_1646_1_353 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_647 ec70422_1646_1_662) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1235 n K (ec70422_1646_1_559 n) (ec70422_1646_1_353 K) ec70422_1646_1_647 ec70422_1646_1_662 (ec70422_1646_1_1397 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1437 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_50 (ec70422_1646_1_362 K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_50 ec70422_1646_1_390 (ec70422_1646_1_362 K) (ec70422_1646_1_1415 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1438 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) ec70422_1646_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 ec70422_1646_1_50) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K ec70422_1646_1_50 ec70422_1646_1_390 (ec70422_1646_1_362 K) (ec70422_1646_1_1415 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1439 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1646_1_388) (Nat.mul (nat_lit 100) ec70422_1646_1_620) :=
  fun (n K : Real) ↦ ec70422_1646_1_1242 n K ec70422_1646_1_388 ec70422_1646_1_620 (nat_lit 100) (ec70422_1646_1_1417 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1440 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70422_1646_1_388)) (Nat.mul (nat_lit 594) ec70422_1646_1_624) :=
  fun (n K : Real) ↦ ec70422_1646_1_1240 n K ec70422_1646_1_388 ec70422_1646_1_624 (nat_lit 594) (ec70422_1646_1_1416 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1444 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 16777215)) ec70422_1646_1_1017) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_1017 Bool.false (nat_lit 16777215) (ec70422_1646_1_1414 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1449 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_353 K) (ec70422_1646_1_87 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_668 ec70422_1646_1_848) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1400 n K (ec70422_1646_1_1234 n K ec70422_1646_1_487 (ec70422_1646_1_87 K) (ec70422_1646_1_1204 n K) (ec70422_1646_1_1232 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1454 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_668 ec70422_1646_1_848) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1449 n K (ec70422_1646_1_841 K)

omit [Fintype I] in
theorem ec70422_1646_1_1458 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_23 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 ec70422_1646_1_5) :=
  fun (n K : Real) ↦ ec70422_1646_1_1230 n K ec70422_1646_1_5 (ec70422_1646_1_23 K) ec70422_1646_1_211 (ec70422_1646_1_1437 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1459 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K) ec70422_1646_1_5 ec70422_1646_1_211 :=
  fun (n K : Real) ↦ ec70422_1646_1_1231 n K ec70422_1646_1_5 (ec70422_1646_1_23 K) ec70422_1646_1_211 (ec70422_1646_1_1437 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1469 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1034 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1021 ec70422_1646_1_1034) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_1021 ec70422_1646_1_1034 Bool.false Bool.false (ec70422_1646_1_1444 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1475 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) ec70422_1646_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_512 (nat_lit 1)) :=
  fun (n K : Real) ↦ ec70422_1646_1_1234 n K (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45642365268)) (ec70422_1646_1_1459 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1476 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45642365268) ec70422_1646_1_512 (ec70422_1646_1_1214 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_512 (nat_lit 1)) :=
  fun (n K : Real) ↦ ec70422_1646_1_1230 n K (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45642365268)) (ec70422_1646_1_1459 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1477 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1646_1_1007) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_1007 Bool.false (nat_lit 255) (ec70422_1646_1_1454 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1493 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec70422_1646_1_89)) (Nat.mul (nat_lit 69) ec70422_1646_1_544) :=
  fun (n K : Real) ↦ ec70422_1646_1_1240 n K ec70422_1646_1_89 ec70422_1646_1_544 (nat_lit 69) (ec70422_1646_1_1476 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1500 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_391 n) (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_764 ec70422_1646_1_737) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1236 n K (ec70422_1646_1_340 n) (ec70422_1646_1_391 n) ec70422_1646_1_764 ec70422_1646_1_737 (ec70422_1646_1_1230 n K ec70422_1646_1_378 (ec70422_1646_1_340 n) (ec70422_1646_1_1137 n K) (ec70422_1646_1_1332 n K)) (ec70422_1646_1_1234 n K ec70422_1646_1_357 (ec70422_1646_1_391 n) (ec70422_1646_1_1104 n K) (ec70422_1646_1_1338 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1501 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_764 ec70422_1646_1_737) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1500 n K (ec70422_1646_1_365 n)

omit [Fintype I] in
theorem ec70422_1646_1_1503 :
    ∀ (n K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add (nat_lit 0) ec70422_1646_1_532) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1235 n K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1233 n K)) (ec70422_1646_1_1475 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1504 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add (nat_lit 0) ec70422_1646_1_532) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1503 n K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1646_1_1509 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) ec70422_1646_1_409 ec70422_1646_1_641 → @LT.lt.{0} Real Real.instLT ec70422_1646_1_128 ec70422_1646_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_564 ec70422_1646_1_641) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1235 n K ec70422_1646_1_128 ec70422_1646_1_409 ec70422_1646_1_564 ec70422_1646_1_641 (ec70422_1646_1_1493 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1519 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1646_1_1003) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_1003 Bool.false (nat_lit 255) (ec70422_1646_1_1501 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1521 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_847 ec70422_1646_1_565) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1241 n K (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) ec70422_1646_1_847 ec70422_1646_1_565 (ec70422_1646_1_1230 n K ec70422_1646_1_487 (ec70422_1646_1_87 K) (ec70422_1646_1_1204 n K) (ec70422_1646_1_1232 n K)) (ec70422_1646_1_1458 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1522 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_847 ec70422_1646_1_565) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1521 n K (ec70422_1646_1_41 K)

omit [Fintype I] in
theorem ec70422_1646_1_1524 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 2191520320)) ec70422_1646_1_562) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_562 Bool.true (nat_lit 2191520320) (ec70422_1646_1_1504 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1535 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_559 n) (ec70422_1646_1_399 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_836 ec70422_1646_1_650) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1236 n K (ec70422_1646_1_399 n) (ec70422_1646_1_559 n) ec70422_1646_1_836 ec70422_1646_1_650 (ec70422_1646_1_1230 n K ec70422_1646_1_441 (ec70422_1646_1_399 n) (ec70422_1646_1_1165 n K) (ec70422_1646_1_1308 n K)) (ec70422_1646_1_1398 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1538 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_836 ec70422_1646_1_650) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1535 n K (ec70422_1646_1_1047 n)

omit [Fintype I] in
theorem ec70422_1646_1_1543 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1646_1_973) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_973 Bool.false (nat_lit 255) (ec70422_1646_1_1522 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1554 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 255)) ec70422_1646_1_982) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_982 Bool.false (nat_lit 255) (ec70422_1646_1_1538 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1559 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_985 ec70422_1646_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_985 ec70422_1646_1_1035 Bool.false Bool.false (ec70422_1646_1_1543 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1568 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1011 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_990 ec70422_1646_1_1011) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_990 ec70422_1646_1_1011 Bool.false Bool.false (ec70422_1646_1_1554 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1590 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70422_1646_1_96 ec70422_1646_1_44)) (Nat.add ec70422_1646_1_724 ec70422_1646_1_716) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1646_1_1233 n K) ec70422_1646_1_96 ec70422_1646_1_44 ec70422_1646_1_724 ec70422_1646_1_716 (ec70422_1646_1_1240 n K ec70422_1646_1_46 ec70422_1646_1_698 (nat_lit 1) (ec70422_1646_1_1230 n K ec70422_1646_1_309 ec70422_1646_1_46 (ec70422_1646_1_1083 n K) (ec70422_1646_1_1351 n K))) (ec70422_1646_1_1230 n K ec70422_1646_1_337 ec70422_1646_1_44 (ec70422_1646_1_1094 n K) (ec70422_1646_1_1345 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1601 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1233 n K) ec70422_1646_1_43 ec70422_1646_1_691 → @Eq.{1} Real ec70422_1646_1_43 ec70422_1646_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_975 ec70422_1646_1_691) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1236 n K ec70422_1646_1_228 ec70422_1646_1_43 ec70422_1646_1_975 ec70422_1646_1_691 (ec70422_1646_1_1590 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1633 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1021 ec70422_1646_1_1034) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1469 n K (ec70422_1646_1_1237 n K ec70422_1646_1_1028 Bool.false (nat_lit 255) (ec70422_1646_1_1236 n K (ec70422_1646_1_387 n) (ec70422_1646_1_399 n) ec70422_1646_1_840 ec70422_1646_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec70422_1646_1_1233 n K) (ec70422_1646_1_370 n) ec70422_1646_1_840 (ec70422_1646_1_1234 n K ec70422_1646_1_457 (ec70422_1646_1_370 n) (ec70422_1646_1_1176 n K) (ec70422_1646_1_1299 n K))) (ec70422_1646_1_1234 n K ec70422_1646_1_441 (ec70422_1646_1_399 n) (ec70422_1646_1_1165 n K) (ec70422_1646_1_1308 n K)) (ec70422_1646_1_377 n)))

omit [Fintype I] in
theorem ec70422_1646_1_1640 :
    ∀ (n K : Real), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_559 n) (ec70422_1646_1_353 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_647 ec70422_1646_1_662) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1420 n K (ec70422_1646_1_1373 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1647 :
    ∀ (n K : Real), @Eq.{1} Real ec70422_1646_1_390 ec70422_1646_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_682 ec70422_1646_1_612) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1370 n K (ec70422_1646_1_1438 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1649 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_682 ec70422_1646_1_612) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1647 n K ec70422_1646_1_432

omit [Fintype I] in
theorem ec70422_1646_1_1656 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 1073740287)) ec70422_1646_1_908) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_908 Bool.false (nat_lit 1073740287) (ec70422_1646_1_1649 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1661 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1056 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_918 ec70422_1646_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_918 ec70422_1646_1_1056 Bool.false Bool.false (ec70422_1646_1_1656 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1673 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_985 ec70422_1646_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1559 n K (ec70422_1646_1_1237 n K ec70422_1646_1_1027 Bool.false (nat_lit 255) (ec70422_1646_1_1241 n K (ec70422_1646_1_370 n) (ec70422_1646_1_66 n) ec70422_1646_1_842 ec70422_1646_1_835 (ec70422_1646_1_1230 n K ec70422_1646_1_457 (ec70422_1646_1_370 n) (ec70422_1646_1_1176 n K) (ec70422_1646_1_1299 n K)) (ec70422_1646_1_1242 n K (ec70422_1646_1_12 n) ec70422_1646_1_817 (nat_lit 6) (ec70422_1646_1_1324 n K)) (ec70422_1646_1_264 n)))

omit [Fintype I] in
theorem ec70422_1646_1_1677 :
    ∀ (n K : Real), @LT.lt.{0} Real Real.instLT ec70422_1646_1_128 ec70422_1646_1_409 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_564 ec70422_1646_1_641) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1509 n K (ec70422_1646_1_1439 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1678 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_564 ec70422_1646_1_641) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1677 n K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit [Fintype I] in
theorem ec70422_1646_1_1680 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1124 ec70422_1646_1_1129) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_1124 ec70422_1646_1_1129 Bool.false Bool.false (ec70422_1646_1_1673 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1683 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 35651532)) ec70422_1646_1_885) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_885 Bool.true (nat_lit 35651532) (ec70422_1646_1_1678 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1688 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1009 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_903 ec70422_1646_1_1009) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_903 ec70422_1646_1_1009 Bool.true Bool.false (ec70422_1646_1_1683 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1689 :
    ∀ (n K : Real), @Eq.{1} Real ec70422_1646_1_43 ec70422_1646_1_228 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_975 ec70422_1646_1_691) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1601 n K (ec70422_1646_1_1234 n K ec70422_1646_1_285 ec70422_1646_1_43 (ec70422_1646_1_1059 n K) (ec70422_1646_1_1357 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1690 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_975 ec70422_1646_1_691) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1689 n K ec70422_1646_1_260

omit [Fintype I] in
theorem ec70422_1646_1_1693 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.mul (Nat.succ (nat_lit 1073740287)) ec70422_1646_1_1052) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1237 n K ec70422_1646_1_1052 Bool.false (nat_lit 1073740287) (ec70422_1646_1_1690 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1698 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_990 ec70422_1646_1_1011) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1568 n K (ec70422_1646_1_1477 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1701 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1133 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1106 ec70422_1646_1_1133) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_1106 ec70422_1646_1_1133 Bool.false Bool.false (ec70422_1646_1_1698 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1713 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_903 ec70422_1646_1_1009) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1688 n K (ec70422_1646_1_1519 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1733 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1106 ec70422_1646_1_1133) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1701 n K (ec70422_1646_1_1633 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1734 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_918 ec70422_1646_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1661 n K (ec70422_1646_1_1693 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1746 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1124 ec70422_1646_1_1129) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) ↦ ec70422_1646_1_1680 n K (ec70422_1646_1_1734 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1747 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) ec70422_1646_1_1229 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1233 n K) (Nat.add ec70422_1646_1_1205 ec70422_1646_1_1229) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) ↦ ec70422_1646_1_1239 n K ec70422_1646_1_1205 ec70422_1646_1_1229 Bool.false Bool.true (ec70422_1646_1_1746 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_209 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_227 :
    Nat :=
  ec70422_1919_1_209 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_230 :
    Nat :=
  ec70422_1919_1_165 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_237 :
    Nat :=
  ec70422_1919_1_187 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_257 :
    Nat :=
  ec70422_1919_1_177 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_246

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_246

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_283 :
    Nat :=
  ec70422_1919_1_187 ec70422_1919_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_309 :
    Nat :=
  ec70422_1919_1_209 ec70422_1919_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_315 :
    Nat :=
  ec70422_1919_1_177 ec70422_1919_1_31

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_318 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1919_1_230

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_324 :
    Nat :=
  ec70422_1919_1_280 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_333 :
    Nat :=
  Nat.mul (nat_lit 425) ec70422_1919_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_339 :
    Nat :=
  ec70422_1919_1_278 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_360 :
    Nat :=
  ec70422_1919_1_165 ec70422_1919_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_391 :
    Nat :=
  ec70422_1919_1_177 ec70422_1919_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_397 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_324

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_408 :
    Nat :=
  ec70422_1919_1_278 ec70422_1919_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_410 :
    Nat :=
  ec70422_1919_1_280 ec70422_1919_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_411 :
    Nat :=
  ec70422_1919_1_209 ec70422_1919_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_413 :
    Nat :=
  ec70422_1919_1_187 ec70422_1919_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_420 :
    Nat :=
  Nat.mul (nat_lit 425) ec70422_1919_1_339

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_443 :
    Nat :=
  ec70422_1919_1_278 ec70422_1919_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_448 :
    Nat :=
  Nat.add ec70422_1919_1_408 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_455 :
    Nat :=
  Nat.mul (nat_lit 128) ec70422_1919_1_391

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_467 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1919_1_413

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_469 :
    Nat :=
  ec70422_1919_1_280 ec70422_1919_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_470 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec70422_1919_1_397

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_472 :
    Nat :=
  ec70422_1919_1_280 ec70422_1919_1_137

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_479 :
    Nat :=
  Nat.mul (nat_lit 26) ec70422_1919_1_469

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_488 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec70422_1919_1_448

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_501 :
    Nat :=
  Nat.mul (nat_lit 16) ec70422_1919_1_472

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_505 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_508 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_491

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_510 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_512 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_491

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_518 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_497

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_521 :
    Nat :=
  Nat.add ec70422_1919_1_360 ec70422_1919_1_230

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_522 :
    Nat :=
  ec70422_1919_1_505 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_524 :
    Nat :=
  ec70422_1919_1_517 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_526 :
    Nat :=
  ec70422_1919_1_518 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_532 :
    Nat :=
  ec70422_1919_1_508 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_533 :
    Nat :=
  ec70422_1919_1_510 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_535 :
    Nat :=
  ec70422_1919_1_512 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_541 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_544 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_546 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_548 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_551 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_10

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_554 :
    Nat :=
  Nat.mul (nat_lit 4) ec70422_1919_1_522

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_555 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_4

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_557 :
    Nat :=
  Nat.add ec70422_1919_1_318 ec70422_1919_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_559 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_562 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_535

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_567 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1919_1_544

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_571 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_573 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_575 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_576 :
    Nat :=
  Nat.mul (nat_lit 67108864) ec70422_1919_1_541

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_581 :
    Nat :=
  Nat.add ec70422_1919_1_336 ec70422_1919_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_582 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_94

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_583 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1919_1_551

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_588 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_85

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_590 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_94

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_592 :
    Nat :=
  ec70422_1919_1_49 ec70422_1919_1_562

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_594 :
    Nat :=
  ec70422_1919_1_9 ec70422_1919_1_559

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_597 :
    Nat :=
  Nat.add ec70422_1919_1_467 ec70422_1919_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_599 :
    Nat :=
  Nat.mul (nat_lit 11) ec70422_1919_1_590

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_601 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_602 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_603 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_605 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_608 :
    Nat :=
  Nat.add ec70422_1919_1_333 ec70422_1919_1_455

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_609 :
    Nat :=
  Nat.add ec70422_1919_1_443 ec70422_1919_1_324

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_611 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_152

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_614 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_152

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_621 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 201326566)) ec70422_1919_1_583

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_626 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_581

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_632 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1919_1_614

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_633 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_265

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_634 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_213

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_635 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_265

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_637 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_213

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_638 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_245

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_639 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1919_1_601

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_640 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_245

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_644 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1919_1_611

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_646 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 415)) ec70422_1919_1_609

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_649 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_597

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_653 :
    Nat :=
  ec70422_1919_1_3 ec70422_1919_1_608

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_658 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_659 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_660 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_662 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_663 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_286

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_665 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_286

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_670 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_674 :
    Nat :=
  Nat.add ec70422_1919_1_420 ec70422_1919_1_501

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_675 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_676 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_395

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_677 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_678 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1919_1_660

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_679 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_683 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_685 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_449

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_688 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_689 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_449

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_690 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_693 :
    Nat :=
  Nat.add ec70422_1919_1_521 ec70422_1919_1_411

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_697 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_702 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1919_1_688

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_704 :
    Nat :=
  ec70422_1919_1_508 ec70422_1919_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_705 :
    Nat :=
  ec70422_1919_1_505 ec70422_1919_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_709 :
    Nat :=
  Nat.mul (nat_lit 4) ec70422_1919_1_689

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_712 :
    Nat :=
  ec70422_1919_1_512 ec70422_1919_1_482

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_713 :
    Nat :=
  ec70422_1919_1_517 ec70422_1919_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_714 :
    Nat :=
  ec70422_1919_1_518 ec70422_1919_1_482

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_716 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1919_1_683

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_719 :
    Nat :=
  ec70422_1919_1_510 ec70422_1919_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_726 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1919_1_704

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_728 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1919_1_714

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_743 :
    Nat :=
  Nat.add ec70422_1919_1_524 ec70422_1919_1_555

omit [Fintype I] in
theorem ec70422_1919_1_749 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_141 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)

omit [Fintype I] in
theorem ec70422_1919_1_750 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)

omit [Fintype I] in
theorem ec70422_1919_1_754 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_141 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)

omit [Fintype I] in
theorem ec70422_1919_1_755 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) ec70422_1919_1_141 (ec70422_1919_1_721 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_757 :
    Nat :=
  Nat.add ec70422_1919_1_533 ec70422_1919_1_582

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_758 :
    Nat :=
  ec70422_1919_1_9 ec70422_1919_1_743

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_765 :
    Nat :=
  Nat.add ec70422_1919_1_488 ec70422_1919_1_646

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_766 :
    Nat :=
  Nat.add ec70422_1919_1_526 ec70422_1919_1_611

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_767 :
    Nat :=
  Nat.add ec70422_1919_1_582 ec70422_1919_1_551

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_769 :
    Nat :=
  Nat.add ec70422_1919_1_674 ec70422_1919_1_470

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_771 :
    Nat :=
  Nat.add ec70422_1919_1_554 ec70422_1919_1_602

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_773 :
    Nat :=
  ec70422_1919_1_49 ec70422_1919_1_766

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_775 :
    Nat :=
  Nat.add ec70422_1919_1_576 ec70422_1919_1_602

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_776 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec70422_1919_1_771

omit [Fintype I] in
theorem ec70422_1919_1_784 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_135 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_790 :
    Nat :=
  Nat.add ec70422_1919_1_637 ec70422_1919_1_588

omit [Fintype I] in
theorem ec70422_1919_1_795 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_135 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_796 :
    Nat :=
  Nat.add ec70422_1919_1_639 ec70422_1919_1_575

omit [Fintype I] in
theorem ec70422_1919_1_799 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)

omit [Fintype I] in
theorem ec70422_1919_1_803 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) ec70422_1919_1_135 (ec70422_1919_1_745 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n)

omit [Fintype I] in
theorem ec70422_1919_1_808 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_150 d) :=
  fun (n : Real) ↦ ec70422_1919_1_217 (ec70422_1919_1_751 n)

omit [Fintype I] in
theorem ec70422_1919_1_809 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) d t :=
  fun (n : Real) ↦ ec70422_1919_1_258 (ec70422_1919_1_751 n)

omit [Fintype I] in
theorem ec70422_1919_1_810 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_150 d) :=
  fun (n : Real) ↦ ec70422_1919_1_242 (ec70422_1919_1_751 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_814 :
    Nat :=
  ec70422_1919_1_35 ec70422_1919_1_775

omit [Fintype I] in
theorem ec70422_1919_1_821 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_785 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_785 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_785 n)

omit [Fintype I] in
theorem ec70422_1919_1_827 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_785 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_785 n)

omit [Fintype I] in
theorem ec70422_1919_1_831 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_785 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_785 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_785 n)

omit [Fintype I] in
theorem ec70422_1919_1_836 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) ec70422_1919_1_150 (ec70422_1919_1_751 n) :=
  fun (n : Real) ↦ ec70422_1919_1_214 (ec70422_1919_1_751 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_846 :
    Nat :=
  Nat.add ec70422_1919_1_603 ec70422_1919_1_635

omit [Fintype I] in
theorem ec70422_1919_1_848 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_837 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_837 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_837 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_850 :
    Nat :=
  Nat.add ec70422_1919_1_573 ec70422_1919_1_663

omit [Fintype I] in
theorem ec70422_1919_1_868 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_837 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_837 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_837 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_870 :
    Nat :=
  Nat.add ec70422_1919_1_638 ec70422_1919_1_605

omit [Fintype I] in
theorem ec70422_1919_1_874 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_806 n)

omit [Fintype I] in
theorem ec70422_1919_1_879 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_806 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_806 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_806 n)

omit [Fintype I] in
theorem ec70422_1919_1_880 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_837 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_837 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_837 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_837 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_884 :
    Nat :=
  ec70422_1919_1_23 ec70422_1919_1_796

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_887 :
    Nat :=
  ec70422_1919_1_39 ec70422_1919_1_790

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_895 :
    Nat :=
  Nat.add ec70422_1919_1_614 ec70422_1919_1_658

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_896 :
    Nat :=
  Nat.add ec70422_1919_1_665 ec70422_1919_1_605

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_898 :
    Nat :=
  Nat.add ec70422_1919_1_544 ec70422_1919_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_900 :
    Nat :=
  Nat.add ec70422_1919_1_628 ec70422_1919_1_648

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_903 :
    Nat :=
  ec70422_1919_1_0 ec70422_1919_1_846

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_904 :
    Nat :=
  ec70422_1919_1_23 ec70422_1919_1_850

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_906 :
    Nat :=
  ec70422_1919_1_50 ec70422_1919_1_870

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_912 :
    Nat :=
  ec70422_1919_1_50 ec70422_1919_1_898

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_913 :
    Nat :=
  ec70422_1919_1_39 ec70422_1919_1_895

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_914 :
    Nat :=
  ec70422_1919_1_23 ec70422_1919_1_896

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_915 :
    Nat :=
  Nat.add ec70422_1919_1_571 ec70422_1919_1_712

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_918 :
    Nat :=
  Nat.add ec70422_1919_1_679 ec70422_1919_1_640

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_920 :
    Nat :=
  Nat.add ec70422_1919_1_567 ec70422_1919_1_726

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_921 :
    Nat :=
  Nat.add ec70422_1919_1_662 ec70422_1919_1_670

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_922 :
    Nat :=
  Nat.add ec70422_1919_1_599 ec70422_1919_1_719

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_923 :
    Nat :=
  ec70422_1919_1_50 ec70422_1919_1_918

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_924 :
    Nat :=
  ec70422_1919_1_39 ec70422_1919_1_915

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_925 :
    Nat :=
  Nat.add ec70422_1919_1_632 ec70422_1919_1_702

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_926 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec70422_1919_1_920

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_927 :
    Nat :=
  ec70422_1919_1_35 ec70422_1919_1_922

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_928 :
    Nat :=
  Nat.add ec70422_1919_1_678 ec70422_1919_1_690

omit [Fintype I] in
theorem ec70422_1919_1_933 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456492) ec70422_1919_1_155 (ec70422_1919_1_909 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_155 d) :=
  fun (n : Real) ↦ ec70422_1919_1_240 (ec70422_1919_1_909 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_939 :
    Nat :=
  ec70422_1919_1_35 ec70422_1919_1_925

omit [Fintype I] in
theorem ec70422_1919_1_941 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_935 n)

omit [Fintype I] in
theorem ec70422_1919_1_943 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_935 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_935 n)

omit [Fintype I] in
theorem ec70422_1919_1_946 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_935 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_949 :
    Nat :=
  Nat.add ec70422_1919_1_675 ec70422_1919_1_709

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_960 :
    Nat :=
  Nat.add ec70422_1919_1_728 ec70422_1919_1_676

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_962 :
    Nat :=
  Nat.add ec70422_1919_1_719 ec70422_1919_1_689

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_966 :
    Nat :=
  ec70422_1919_1_0 ec70422_1919_1_949

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_968 :
    Nat :=
  Nat.add ec70422_1919_1_712 ec70422_1919_1_712

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_969 :
    Nat :=
  Nat.add ec70422_1919_1_716 ec70422_1919_1_713

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_971 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_960

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_972 :
    Nat :=
  Nat.add ec70422_1919_1_592 ec70422_1919_1_773

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_977 :
    Nat :=
  Nat.add ec70422_1919_1_705 ec70422_1919_1_757

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_979 :
    Nat :=
  Nat.add ec70422_1919_1_685 ec70422_1919_1_767

omit [Fintype I] in
theorem ec70422_1919_1_981 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) ec70422_1919_1_125 ec70422_1919_1_243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_935 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1919_1_125) (Nat.mul n_1 ec70422_1919_1_243) :=
  fun (n : Real) ↦ ec70422_1919_1_946 n ec70422_1919_1_125 ec70422_1919_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_984 :
    Nat :=
  ec70422_1919_1_3 ec70422_1919_1_977

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_986 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec70422_1919_1_979

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_987 :
    Nat :=
  Nat.add ec70422_1919_1_914 ec70422_1919_1_594

omit [Fintype I] in
theorem ec70422_1919_1_988 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_246 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)

omit [Fintype I] in
theorem ec70422_1919_1_990 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) ec70422_1919_1_246 (ec70422_1919_1_974 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)

omit [Fintype I] in
theorem ec70422_1919_1_991 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)

omit [Fintype I] in
theorem ec70422_1919_1_992 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3492) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3492) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3492) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_246 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)

omit [Fintype I] in
theorem ec70422_1919_1_993 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_989 n)

omit [Fintype I] in
theorem ec70422_1919_1_994 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_989 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_989 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_989 n)

omit [Fintype I] in
theorem ec70422_1919_1_995 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_989 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_989 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_989 n)

omit [Fintype I] in
theorem ec70422_1919_1_996 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_989 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_989 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_997 :
    Nat :=
  Nat.add ec70422_1919_1_633 ec70422_1919_1_921

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_998 :
    Nat :=
  Nat.add ec70422_1919_1_927 ec70422_1919_1_621

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_999 :
    Nat :=
  ec70422_1919_1_0 ec70422_1919_1_997

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1001 :
    Nat :=
  Nat.add ec70422_1919_1_548 ec70422_1919_1_968

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1002 :
    Nat :=
  Nat.add ec70422_1919_1_928 ec70422_1919_1_634

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1004 :
    Nat :=
  ec70422_1919_1_39 ec70422_1919_1_1002

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1005 :
    Nat :=
  ec70422_1919_1_32 ec70422_1919_1_1001

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1006 :
    Nat :=
  Nat.add ec70422_1919_1_659 ec70422_1919_1_962

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1008 :
    Nat :=
  ec70422_1919_1_0 ec70422_1919_1_1006

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1009 :
    Nat :=
  Nat.add ec70422_1919_1_969 ec70422_1919_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1013 :
    Nat :=
  Nat.add ec70422_1919_1_814 ec70422_1919_1_776

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1014 :
    Nat :=
  ec70422_1919_1_50 ec70422_1919_1_1009

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1017 :
    Nat :=
  Nat.add ec70422_1919_1_906 ec70422_1919_1_904

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1018 :
    Nat :=
  Nat.add ec70422_1919_1_884 ec70422_1919_1_923

omit [Fintype I] in
theorem ec70422_1919_1_1021 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) ec70422_1919_1_105 (ec70422_1919_1_471 n) :=
  fun (n : Real) ↦ ec70422_1919_1_750 n ec70422_1919_1_105 (ec70422_1919_1_434 n) (ec70422_1919_1_471 n) (ec70422_1919_1_755 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1022 :
    Nat :=
  Nat.add ec70422_1919_1_971 ec70422_1919_1_887

omit [Fintype I] in
theorem ec70422_1919_1_1031 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) ec70422_1919_1_79 (ec70422_1919_1_700 n) :=
  fun (n : Real) ↦ ec70422_1919_1_799 n ec70422_1919_1_79 (ec70422_1919_1_55 n) (ec70422_1919_1_700 n) (ec70422_1919_1_803 n)

omit [Fintype I] in
theorem ec70422_1919_1_1033 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) ec70422_1919_1_104 ec70422_1919_1_717 :=
  fun (n : Real) ↦ ec70422_1919_1_809 n ec70422_1919_1_104 (ec70422_1919_1_55 n) ec70422_1919_1_717 (ec70422_1919_1_836 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1040 :
    Nat :=
  Nat.add ec70422_1919_1_1004 ec70422_1919_1_913

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1041 :
    Nat :=
  Nat.add ec70422_1919_1_924 ec70422_1919_1_1005

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1043 :
    Nat :=
  Nat.add ec70422_1919_1_999 ec70422_1919_1_966

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1045 :
    Nat :=
  Nat.add ec70422_1919_1_758 ec70422_1919_1_1018

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1046 :
    Nat :=
  Nat.add ec70422_1919_1_1014 ec70422_1919_1_912

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1049 :
    Nat :=
  Nat.add ec70422_1919_1_926 ec70422_1919_1_1017

omit [Fintype I] in
theorem ec70422_1919_1_1051 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) ec70422_1919_1_59 ec70422_1919_1_308 :=
  fun (n : Real) ↦ ec70422_1919_1_750 n ec70422_1919_1_59 n ec70422_1919_1_308 (ec70422_1919_1_1021 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1054 :
    Nat :=
  Nat.add ec70422_1919_1_986 ec70422_1919_1_1008

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1058 :
    Nat :=
  Nat.add ec70422_1919_1_984 ec70422_1919_1_1013

omit [Fintype I] in
theorem ec70422_1919_1_1061 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) d t :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1062 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_491 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1063 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1064 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_491 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1066 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_1065 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1067 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) Bool.true :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_1065 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1068 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) Bool.false :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_1065 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1069 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_1065 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1070 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) Bool.false :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_1065 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1071 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_1065 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1072 :
    Nat :=
  Nat.add ec70422_1919_1_972 ec70422_1919_1_1022

omit [Fintype I] in
theorem ec70422_1919_1_1073 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_497 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)

omit [Fintype I] in
theorem ec70422_1919_1_1074 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)

omit [Fintype I] in
theorem ec70422_1919_1_1076 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_497 (ec70422_1919_1_1053 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)

omit [Fintype I] in
theorem ec70422_1919_1_1077 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_497 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)

omit [Fintype I] in
theorem ec70422_1919_1_1078 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1919_1_1075 n)

omit [Fintype I] in
theorem ec70422_1919_1_1079 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_1075 n)

omit [Fintype I] in
theorem ec70422_1919_1_1080 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_1075 n)

omit [Fintype I] in
theorem ec70422_1919_1_1081 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_1075 n)

omit [Fintype I] in
theorem ec70422_1919_1_1082 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_1075 n)

omit [Fintype I] in
theorem ec70422_1919_1_1083 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_1075 n)

omit [Fintype I] in
theorem ec70422_1919_1_1084 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1075 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_1075 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1088 :
    Nat :=
  Nat.add ec70422_1919_1_903 ec70422_1919_1_1043

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1092 :
    Nat :=
  Nat.add ec70422_1919_1_939 ec70422_1919_1_1041

omit [Fintype I] in
theorem ec70422_1919_1_1094 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec70422_1919_1_135 (ec70422_1919_1_745 n) ec70422_1919_1_31 ec70422_1919_1_316 :=
  fun (n : Real) ↦ ec70422_1919_1_799 n ec70422_1919_1_31 (ec70422_1919_1_515 n) ec70422_1919_1_316 (ec70422_1919_1_1031 n)

omit [Fintype I] in
theorem ec70422_1919_1_1096 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70422_1919_1_150 (ec70422_1919_1_751 n) ec70422_1919_1_16 ec70422_1919_1_332 :=
  fun (n : Real) ↦ ec70422_1919_1_809 n ec70422_1919_1_16 ec70422_1919_1_520 ec70422_1919_1_332 (ec70422_1919_1_1033 n)

omit [Fintype I] in
theorem ec70422_1919_1_1097 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_141 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_754 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec70422_1919_1_1051 n)

omit [Fintype I] in
theorem ec70422_1919_1_1102 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) ec70422_1919_1_137 ec70422_1919_1_774 :=
  fun (n : Real) ↦ ec70422_1919_1_991 n ec70422_1919_1_137 (ec70422_1919_1_515 n) ec70422_1919_1_774 (ec70422_1919_1_990 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1103 :
    Nat :=
  Nat.add ec70422_1919_1_987 ec70422_1919_1_1045

omit [Fintype I] in
theorem ec70422_1919_1_1115 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_493 (ec70422_1919_1_1108 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)

omit [Fintype I] in
theorem ec70422_1919_1_1116 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)

omit [Fintype I] in
theorem ec70422_1919_1_1118 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)

omit [Fintype I] in
theorem ec70422_1919_1_1119 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 805306744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 805306744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 805306744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_493 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)

omit [Fintype I] in
theorem ec70422_1919_1_1120 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_1117 n)

omit [Fintype I] in
theorem ec70422_1919_1_1121 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_1117 n)

omit [Fintype I] in
theorem ec70422_1919_1_1122 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1919_1_1117 n)

omit [Fintype I] in
theorem ec70422_1919_1_1123 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_1117 n)

omit [Fintype I] in
theorem ec70422_1919_1_1124 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_1117 n)

omit [Fintype I] in
theorem ec70422_1919_1_1125 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1117 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1919_1_1117 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1126 :
    Nat :=
  Nat.add ec70422_1919_1_998 ec70422_1919_1_1088

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1127 :
    Nat :=
  Nat.add ec70422_1919_1_1046 ec70422_1919_1_1049

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1132 :
    Nat :=
  Nat.add ec70422_1919_1_1054 ec70422_1919_1_1058

omit [Fintype I] in
theorem ec70422_1919_1_1133 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) ec70422_1919_1_81 ec70422_1919_1_565 :=
  fun (n : Real) ↦ ec70422_1919_1_991 n ec70422_1919_1_81 ec70422_1919_1_519 ec70422_1919_1_565 (ec70422_1919_1_1102 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1134 :
    Nat :=
  Nat.add ec70422_1919_1_1040 ec70422_1919_1_1092

omit [Fintype I] in
theorem ec70422_1919_1_1136 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n) ec70422_1919_1_34 ec70422_1919_1_358 :=
  fun (n : Real) ↦ ec70422_1919_1_991 n ec70422_1919_1_34 ec70422_1919_1_211 ec70422_1919_1_358 (ec70422_1919_1_1133 n)

omit [Fintype I] in
theorem ec70422_1919_1_1137 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_483 (ec70422_1919_1_1042 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_483 ec70422_1919_1_65 (ec70422_1919_1_1042 n I ec_h0) (ec70422_1919_1_1063 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1138 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3492) ec70422_1919_1_246 (ec70422_1919_1_974 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_246 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1919_1_992 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3492)) (ec70422_1919_1_1136 n)

omit [Fintype I] in
theorem ec70422_1919_1_1139 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_482 (ec70422_1919_1_1044 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_482 (ec70422_1919_1_55 n) (ec70422_1919_1_1044 n) (ec70422_1919_1_1076 n)

omit [Fintype I] in
theorem ec70422_1919_1_1140 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)) (ec70422_1919_1_55 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_497 ec70422_1919_1_482) :=
  fun (n : Real) ↦ ec70422_1919_1_1077 n ec70422_1919_1_482 (ec70422_1919_1_55 n) (ec70422_1919_1_1044 n) (ec70422_1919_1_1076 n)

omit [Fintype I] in
theorem ec70422_1919_1_1142 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) (ec70422_1919_1_537 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493 ec70422_1919_1_480) :=
  fun (n : Real) ↦ ec70422_1919_1_1118 n ec70422_1919_1_480 (ec70422_1919_1_537 n) (ec70422_1919_1_1104 n) (ec70422_1919_1_1115 n)

omit [Fintype I] in
theorem ec70422_1919_1_1143 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_480 (ec70422_1919_1_1104 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_480 (ec70422_1919_1_537 n) (ec70422_1919_1_1104 n) (ec70422_1919_1_1115 n)

omit [Fintype I] in
theorem ec70422_1919_1_1144 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_451 (ec70422_1919_1_1025 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_451 ec70422_1919_1_72 (ec70422_1919_1_1025 n I ec_h0) (ec70422_1919_1_1137 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1145 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_444 (ec70422_1919_1_1027 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_444 ec70422_1919_1_65 (ec70422_1919_1_1027 n) (ec70422_1919_1_1139 n)

omit [Fintype I] in
theorem ec70422_1919_1_1147 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_502 n ec70422_1919_1_1146 hn

omit [Fintype I] in
theorem ec70422_1919_1_1149 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec70422_1919_1_109) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ (ec70422_1919_1_365 n).1 (ec70422_1919_1_1147 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1150 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_381 (ec70422_1919_1_1020 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_381 ec70422_1919_1_67 (ec70422_1919_1_1020 n I ec_h0) (ec70422_1919_1_1144 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1151 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_395 (ec70422_1919_1_1016 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_395 (ec70422_1919_1_515 n) (ec70422_1919_1_1016 n) (ec70422_1919_1_1145 n)

omit [Fintype I] in
theorem ec70422_1919_1_1152 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) (ec70422_1919_1_434 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493 ec70422_1919_1_449) :=
  fun (n : Real) ↦ ec70422_1919_1_1118 n ec70422_1919_1_449 (ec70422_1919_1_434 n) (ec70422_1919_1_1087 n) (ec70422_1919_1_1143 n)

omit [Fintype I] in
theorem ec70422_1919_1_1153 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_449 (ec70422_1919_1_1087 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_449 (ec70422_1919_1_434 n) (ec70422_1919_1_1087 n) (ec70422_1919_1_1143 n)

omit [Fintype I] in
theorem ec70422_1919_1_1154 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_286 (ec70422_1919_1_1007 n) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_286 (ec70422_1919_1_168 I ec_h0) (ec70422_1919_1_1007 n) (ec70422_1919_1_1150 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1155 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_285 (ec70422_1919_1_1003 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_285 ec70422_1919_1_72 (ec70422_1919_1_1003 n) (ec70422_1919_1_1151 n)

omit [Fintype I] in
theorem ec70422_1919_1_1156 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_245 (ec70422_1919_1_970 n) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_245 ec70422_1919_1_520 (ec70422_1919_1_970 n) (ec70422_1919_1_1154 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1157 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_213 (ec70422_1919_1_978 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_213 ec70422_1919_1_67 (ec70422_1919_1_978 n) (ec70422_1919_1_1155 n)

omit [Fintype I] in
theorem ec70422_1919_1_1158 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_392 (ec70422_1919_1_1050 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_392 (ec70422_1919_1_641 n) (ec70422_1919_1_1050 n) (ec70422_1919_1_1153 n)

omit [Fintype I] in
theorem ec70422_1919_1_1159 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) (ec70422_1919_1_55 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_491 ec70422_1919_1_156) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1064 n I ec_h0 ec70422_1919_1_156 (ec70422_1919_1_55 n) (ec70422_1919_1_919 n) (ec70422_1919_1_1156 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1160 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_156 (ec70422_1919_1_919 n) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_156 (ec70422_1919_1_55 n) (ec70422_1919_1_919 n) (ec70422_1919_1_1156 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1161 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_152 (ec70422_1919_1_783 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_152 ec70422_1919_1_519 (ec70422_1919_1_783 n) (ec70422_1919_1_1157 n)

omit [Fintype I] in
theorem ec70422_1919_1_1162 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_497 ec70422_1919_1_152) :=
  fun (n : Real) ↦ ec70422_1919_1_1073 n ec70422_1919_1_152 ec70422_1919_1_519 (ec70422_1919_1_783 n) (ec70422_1919_1_1157 n)

omit [Fintype I] in
theorem ec70422_1919_1_1163 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n)) ec70422_1919_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_497 ec70422_1919_1_152) :=
  fun (n : Real) ↦ ec70422_1919_1_1077 n ec70422_1919_1_152 ec70422_1919_1_519 (ec70422_1919_1_783 n) (ec70422_1919_1_1157 n)

omit [Fintype I] in
theorem ec70422_1919_1_1164 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_82 ec70422_1919_1_706 :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_82 (ec70422_1919_1_515 n) ec70422_1919_1_706 (ec70422_1919_1_1160 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1165 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_85 (ec70422_1919_1_612 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_85 ec70422_1919_1_520 (ec70422_1919_1_612 n) (ec70422_1919_1_1161 n)

omit [Fintype I] in
theorem ec70422_1919_1_1166 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_337 (ec70422_1919_1_1023 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_337 (ec70422_1919_1_698 n) (ec70422_1919_1_1023 n) (ec70422_1919_1_1158 n)

omit [Fintype I] in
theorem ec70422_1919_1_1167 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_491 ec70422_1919_1_4) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1062 n I ec_h0 ec70422_1919_1_4 ec70422_1919_1_519 ec70422_1919_1_299 (ec70422_1919_1_1164 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1168 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_4 ec70422_1919_1_299 :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1061 n I ec_h0 ec70422_1919_1_4 ec70422_1919_1_519 ec70422_1919_1_299 (ec70422_1919_1_1164 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1169 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) ec70422_1919_1_28 ec70422_1919_1_306 :=
  fun (n : Real) ↦ ec70422_1919_1_1074 n ec70422_1919_1_28 (ec70422_1919_1_288 n) ec70422_1919_1_306 (ec70422_1919_1_1165 n)

omit [Fintype I] in
theorem ec70422_1919_1_1170 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_265 (ec70422_1919_1_902 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_265 (ec70422_1919_1_951 n) (ec70422_1919_1_902 n) (ec70422_1919_1_1166 n)

omit [Fintype I] in
theorem ec70422_1919_1_1171 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_161 (ec70422_1919_1_673 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_161 (ec70422_1919_1_486 n) (ec70422_1919_1_673 n) (ec70422_1919_1_1170 n)

omit [Fintype I] in
theorem ec70422_1919_1_1172 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) (ec70422_1919_1_486 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493 ec70422_1919_1_161) :=
  fun (n : Real) ↦ ec70422_1919_1_1118 n ec70422_1919_1_161 (ec70422_1919_1_486 n) (ec70422_1919_1_673 n) (ec70422_1919_1_1170 n)

omit [Fintype I] in
theorem ec70422_1919_1_1173 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_94 (ec70422_1919_1_591 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_94 n (ec70422_1919_1_591 n) (ec70422_1919_1_1171 n)

omit [Fintype I] in
theorem ec70422_1919_1_1174 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493 ec70422_1919_1_94) :=
  fun (n : Real) ↦ ec70422_1919_1_1118 n ec70422_1919_1_94 n (ec70422_1919_1_591 n) (ec70422_1919_1_1171 n)

omit [Fintype I] in
theorem ec70422_1919_1_1175 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n) ec70422_1919_1_10 (ec70422_1919_1_433 n) :=
  fun (n : Real) ↦ ec70422_1919_1_1116 n ec70422_1919_1_10 ec70422_1919_1_125 (ec70422_1919_1_433 n) (ec70422_1919_1_1173 n)

omit [Fintype I] in
theorem ec70422_1919_1_1176 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 805306744) ec70422_1919_1_493 (ec70422_1919_1_1108 n)) ec70422_1919_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_493 ec70422_1919_1_10) :=
  fun (n : Real) ↦ ec70422_1919_1_1118 n ec70422_1919_1_10 ec70422_1919_1_125 (ec70422_1919_1_433 n) (ec70422_1919_1_1173 n)

omit [Fintype I] in
theorem ec70422_1919_1_1179 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add ec70422_1919_1_884 ec70422_1919_1_923) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1069 n I ec_h0 ec70422_1919_1_884 ec70422_1919_1_923 Bool.false Bool.false (ec70422_1919_1_1066 n I ec_h0 ec70422_1919_1_796 Bool.false (nat_lit 255) (ec70422_1919_1_1068 n I ec_h0 (ec70422_1919_1_100 n) (ec70422_1919_1_515 n) ec70422_1919_1_639 ec70422_1919_1_575 (ec70422_1919_1_1071 n I ec_h0 (ec70422_1919_1_55 n) ec70422_1919_1_601 (nat_lit 8) (ec70422_1919_1_1062 n I ec_h0 ec70422_1919_1_156 (ec70422_1919_1_55 n) (ec70422_1919_1_919 n) (ec70422_1919_1_1156 n I ec_h0))) (ec70422_1919_1_1064 n I ec_h0 ec70422_1919_1_82 (ec70422_1919_1_515 n) ec70422_1919_1_706 (ec70422_1919_1_1160 n I ec_h0)) (ec70422_1919_1_378 n))) (ec70422_1919_1_1066 n I ec_h0 ec70422_1919_1_918 Bool.false (nat_lit 1791) (ec70422_1919_1_1068 n I ec_h0 ec70422_1919_1_67 ec70422_1919_1_520 ec70422_1919_1_679 ec70422_1919_1_640 (ec70422_1919_1_1062 n I ec_h0 ec70422_1919_1_381 ec70422_1919_1_67 (ec70422_1919_1_1020 n I ec_h0) (ec70422_1919_1_1144 n I ec_h0)) (ec70422_1919_1_1064 n I ec_h0 ec70422_1919_1_245 ec70422_1919_1_520 (ec70422_1919_1_970 n) (ec70422_1919_1_1154 n I ec_h0)) ec70422_1919_1_593))

omit [Fintype I] in
theorem ec70422_1919_1_1180 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_592 ec70422_1919_1_773) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1083 n ec70422_1919_1_592 ec70422_1919_1_773 Bool.true Bool.false (ec70422_1919_1_1079 n ec70422_1919_1_562 Bool.true (nat_lit 2293) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_1075 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1919_1_1075 n)) (ec70422_1919_1_1077 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36784)) (ec70422_1919_1_1169 n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70422_1919_1_1079 n ec70422_1919_1_766 Bool.false (nat_lit 2293) (ec70422_1919_1_1081 n ec70422_1919_1_125 ec70422_1919_1_519 ec70422_1919_1_526 ec70422_1919_1_611 (ec70422_1919_1_1073 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36784)) (ec70422_1919_1_1169 n)) (ec70422_1919_1_1163 n) ec70422_1919_1_667))

omit [Fintype I] in
theorem ec70422_1919_1_1181 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1919_1_537 n) (ec70422_1919_1_361 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_705 ec70422_1919_1_757) Bool.false :=
  fun (n : Real) ↦ ec70422_1919_1_1122 n (ec70422_1919_1_537 n) (ec70422_1919_1_361 n) ec70422_1919_1_705 ec70422_1919_1_757 (ec70422_1919_1_1119 n ec70422_1919_1_480 (ec70422_1919_1_537 n) (ec70422_1919_1_1104 n) (ec70422_1919_1_1115 n)) (ec70422_1919_1_1125 n (ec70422_1919_1_221 n) n ec70422_1919_1_533 ec70422_1919_1_582 (ec70422_1919_1_1118 n (nat_lit 1) (ec70422_1919_1_221 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 805306744)) (ec70422_1919_1_1175 n)) (ec70422_1919_1_1174 n))

omit [Fintype I] in
theorem ec70422_1919_1_1182 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) ec70422_1919_1_621 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_927 ec70422_1919_1_621) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1121 n ec70422_1919_1_927 ec70422_1919_1_621 Bool.false Bool.true (ec70422_1919_1_1123 n ec70422_1919_1_922 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_1117 n) (ec70422_1919_1_51 n) (ec70422_1919_1_537 n) ec70422_1919_1_599 ec70422_1919_1_719 (ec70422_1919_1_1124 n n ec70422_1919_1_590 (nat_lit 11) (ec70422_1919_1_1119 n ec70422_1919_1_94 n (ec70422_1919_1_591 n) (ec70422_1919_1_1171 n))) (ec70422_1919_1_1142 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe n ec70422_1919_1_194 (ec70422_1919_1_434 n) (ec70422_1919_1_51 n) (ec70422_1919_1_537 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale n (nat_lit 11) ec70422_1919_1_125 n (ec70422_1919_1_1000 n)) (ec70422_1919_1_1135 n) (ec70422_1919_1_1147 n hn) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 52) ec70422_1919_1_141 (ec70422_1919_1_721 n) (Nat.add ec70422_1919_1_557 ec70422_1919_1_693) ec70422_1919_1_194 (ec70422_1919_1_434 n) (Nat.mul (nat_lit 11) ec70422_1919_1_227) (ec70422_1919_1_165 ec70422_1919_1_105) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_748 n) ec70422_1919_1_125 ec70422_1919_1_227 (nat_lit 11) (ec70422_1919_1_749 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec70422_1919_1_1051 n))) (ec70422_1919_1_754 n ec70422_1919_1_105 (ec70422_1919_1_434 n) (ec70422_1919_1_471 n) (ec70422_1919_1_755 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_748 n) ec70422_1919_1_557 ec70422_1919_1_693 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1919_1_748 n) ec70422_1919_1_201 n ec70422_1919_1_318 ec70422_1919_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1919_1_748 n) ec70422_1919_1_125 ec70422_1919_1_230 (nat_lit 10) (ec70422_1919_1_1097 n)) (ec70422_1919_1_749 n ec70422_1919_1_59 n ec70422_1919_1_308 (ec70422_1919_1_1021 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70422_1919_1_201 ec70422_1919_1_502 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70422_1919_1_502 ec70422_1919_1_201 ec70422_1919_1_655) hn)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_748 n) (ec70422_1919_1_189 n) (ec70422_1919_1_434 n) ec70422_1919_1_521 ec70422_1919_1_411 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1919_1_748 n) n ec70422_1919_1_125 ec70422_1919_1_360 ec70422_1919_1_230 (ec70422_1919_1_754 n ec70422_1919_1_59 n ec70422_1919_1_308 (ec70422_1919_1_1021 n)) (ec70422_1919_1_1097 n)) (ec70422_1919_1_749 n ec70422_1919_1_105 (ec70422_1919_1_434 n) (ec70422_1919_1_471 n) (ec70422_1919_1_755 n)) (ec70422_1919_1_183 n)))))))

omit [Fintype I] in
theorem ec70422_1919_1_1183 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1919_1_434 n) (ec70422_1919_1_189 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_685 ec70422_1919_1_767) Bool.false :=
  fun (n : Real) ↦ ec70422_1919_1_1122 n (ec70422_1919_1_434 n) (ec70422_1919_1_189 n) ec70422_1919_1_685 ec70422_1919_1_767 (ec70422_1919_1_1119 n ec70422_1919_1_449 (ec70422_1919_1_434 n) (ec70422_1919_1_1087 n) (ec70422_1919_1_1143 n)) (ec70422_1919_1_1125 n n ec70422_1919_1_125 ec70422_1919_1_582 ec70422_1919_1_551 (ec70422_1919_1_1174 n) (ec70422_1919_1_1176 n))

omit [Fintype I] in
theorem ec70422_1919_1_1184 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_685 ec70422_1919_1_767) Bool.false :=
  fun (n : Real) ↦ ec70422_1919_1_1183 n (ec70422_1919_1_183 n)

omit [Fintype I] in
theorem ec70422_1919_1_1185 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) ec70422_1919_1_1022 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_972 ec70422_1919_1_1022) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1083 n ec70422_1919_1_972 ec70422_1919_1_1022 Bool.true Bool.false (ec70422_1919_1_1180 n)

omit [Fintype I] in
theorem ec70422_1919_1_1187 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.mul (Nat.succ (nat_lit 24)) ec70422_1919_1_979) Bool.false :=
  fun (n : Real) ↦ ec70422_1919_1_1123 n ec70422_1919_1_979 Bool.false (nat_lit 24) (ec70422_1919_1_1184 n)

omit [Fintype I] in
theorem ec70422_1919_1_1188 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_705 ec70422_1919_1_757) Bool.false :=
  fun (n : Real) ↦ ec70422_1919_1_1181 n (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist n (ec70422_1919_1_434 n) (ec70422_1919_1_189 n) (ec70422_1919_1_537 n) (ec70422_1919_1_361 n) (ec70422_1919_1_1135 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add n n ec70422_1919_1_125 (ec70422_1919_1_221 n) n (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1919_1_221 n)) (ec70422_1919_1_1000 n)) (ec70422_1919_1_183 n))

omit [Fintype I] in
theorem ec70422_1919_1_1189 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_1004 ec70422_1919_1_913) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1083 n ec70422_1919_1_1004 ec70422_1919_1_913 Bool.false Bool.false (ec70422_1919_1_1079 n ec70422_1919_1_1002 Bool.false (nat_lit 767) (ec70422_1919_1_1081 n ec70422_1919_1_353 ec70422_1919_1_67 ec70422_1919_1_928 ec70422_1919_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1919_1_1075 n) ec70422_1919_1_130 ec70422_1919_1_65 ec70422_1919_1_678 ec70422_1919_1_690 (ec70422_1919_1_1080 n ec70422_1919_1_72 ec70422_1919_1_660 (nat_lit 1) (ec70422_1919_1_1073 n ec70422_1919_1_285 ec70422_1919_1_72 (ec70422_1919_1_1003 n) (ec70422_1919_1_1151 n))) (ec70422_1919_1_1073 n ec70422_1919_1_444 ec70422_1919_1_65 (ec70422_1919_1_1027 n) (ec70422_1919_1_1139 n))) (ec70422_1919_1_1077 n ec70422_1919_1_213 ec70422_1919_1_67 (ec70422_1919_1_978 n) (ec70422_1919_1_1155 n)) ec70422_1919_1_375)) (ec70422_1919_1_1079 n ec70422_1919_1_895 Bool.false (nat_lit 767) (ec70422_1919_1_1081 n ec70422_1919_1_519 ec70422_1919_1_72 ec70422_1919_1_614 ec70422_1919_1_658 (ec70422_1919_1_1162 n) (ec70422_1919_1_1077 n ec70422_1919_1_285 ec70422_1919_1_72 (ec70422_1919_1_1003 n) (ec70422_1919_1_1151 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

omit [Fintype I] in
theorem ec70422_1919_1_1190 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.mul (Nat.succ (nat_lit 7)) ec70422_1919_1_977) Bool.false :=
  fun (n : Real) ↦ ec70422_1919_1_1123 n ec70422_1919_1_977 Bool.false (nat_lit 7) (ec70422_1919_1_1188 n)

omit [Fintype I] in
theorem ec70422_1919_1_1191 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) ec70422_1919_1_1008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_986 ec70422_1919_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1121 n ec70422_1919_1_986 ec70422_1919_1_1008 Bool.false Bool.false (ec70422_1919_1_1187 n)

omit [Fintype I] in
theorem ec70422_1919_1_1193 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) ec70422_1919_1_1092 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_1040 ec70422_1919_1_1092) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1083 n ec70422_1919_1_1040 ec70422_1919_1_1092 Bool.false Bool.false (ec70422_1919_1_1189 n)

omit [Fintype I] in
theorem ec70422_1919_1_1195 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) ec70422_1919_1_1013 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_984 ec70422_1919_1_1013) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec70422_1919_1_1121 n ec70422_1919_1_984 ec70422_1919_1_1013 Bool.false Bool.true (ec70422_1919_1_1190 n)

omit [Fintype I] in
theorem ec70422_1919_1_1199 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_924 ec70422_1919_1_1005) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1083 n ec70422_1919_1_924 ec70422_1919_1_1005 Bool.false Bool.false (ec70422_1919_1_1079 n ec70422_1919_1_915 Bool.false (nat_lit 767) (ec70422_1919_1_1084 n ec70422_1919_1_520 (ec70422_1919_1_55 n) ec70422_1919_1_571 ec70422_1919_1_712 (ec70422_1919_1_1073 n ec70422_1919_1_85 ec70422_1919_1_520 (ec70422_1919_1_612 n) (ec70422_1919_1_1161 n)) (ec70422_1919_1_1140 n) (ec70422_1919_1_1148 n hn))) (ec70422_1919_1_1079 n ec70422_1919_1_1001 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1919_1_1075 n) (ec70422_1919_1_288 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_55 n) (ec70422_1919_1_55 n)) ec70422_1919_1_548 ec70422_1919_1_968 (ec70422_1919_1_1073 n ec70422_1919_1_28 (ec70422_1919_1_288 n) ec70422_1919_1_306 (ec70422_1919_1_1165 n)) (ec70422_1919_1_1078 n (ec70422_1919_1_55 n) (ec70422_1919_1_55 n) ec70422_1919_1_712 ec70422_1919_1_712 (ec70422_1919_1_1140 n) (ec70422_1919_1_1140 n)) ((ec70422_1919_1_74 n).2.2.2.2.2.2.2.2.2.2.1 ((ec70422_1919_1_74 n).1 (ec70422_1919_1_1147 n hn) (ec70422_1919_1_1147 n hn)))))

omit [Fintype I] in
theorem ec70422_1919_1_1205 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_999 ec70422_1919_1_966) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1121 n ec70422_1919_1_999 ec70422_1919_1_966 Bool.false Bool.false (ec70422_1919_1_1123 n ec70422_1919_1_997 Bool.false (nat_lit 4) (ec70422_1919_1_1122 n (ec70422_1919_1_951 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_698 n) (ec70422_1919_1_641 n)) ec70422_1919_1_633 ec70422_1919_1_921 (ec70422_1919_1_1119 n ec70422_1919_1_265 (ec70422_1919_1_951 n) (ec70422_1919_1_902 n) (ec70422_1919_1_1166 n)) (ec70422_1919_1_1125 n (ec70422_1919_1_698 n) (ec70422_1919_1_641 n) ec70422_1919_1_662 ec70422_1919_1_670 (ec70422_1919_1_1118 n ec70422_1919_1_337 (ec70422_1919_1_698 n) (ec70422_1919_1_1023 n) (ec70422_1919_1_1158 n)) (ec70422_1919_1_1118 n ec70422_1919_1_392 (ec70422_1919_1_641 n) (ec70422_1919_1_1050 n) (ec70422_1919_1_1153 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec70422_1919_1_698 n) (ec70422_1919_1_641 n)))) (ec70422_1919_1_1123 n ec70422_1919_1_949 Bool.false (nat_lit 4) (ec70422_1919_1_1122 n (ec70422_1919_1_641 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70422_1919_1_434 n)) ec70422_1919_1_675 ec70422_1919_1_709 (ec70422_1919_1_1119 n ec70422_1919_1_392 (ec70422_1919_1_641 n) (ec70422_1919_1_1050 n) (ec70422_1919_1_1153 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_1117 n) (ec70422_1919_1_434 n) ec70422_1919_1_689 (nat_lit 4) (ec70422_1919_1_1152 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec70422_1919_1_641 n) (ec70422_1919_1_434 n) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec70422_1919_1_178 (ec70422_1919_1_434 n) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))))))

omit [Fintype I] in
theorem ec70422_1919_1_1208 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_927 ec70422_1919_1_621) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1182 n hn (ec70422_1919_1_1123 n ec70422_1919_1_583 Bool.true (nat_lit 201326566) (ec70422_1919_1_1120 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1919_1_1117 n)) (ec70422_1919_1_1176 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec70422_1919_1_1213 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) ec70422_1919_1_1088 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_998 ec70422_1919_1_1088) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1121 n ec70422_1919_1_998 ec70422_1919_1_1088 Bool.true Bool.true (ec70422_1919_1_1208 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1215 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add ec70422_1919_1_758 ec70422_1919_1_1018) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1069 n I ec_h0 ec70422_1919_1_758 ec70422_1919_1_1018 Bool.false Bool.false (ec70422_1919_1_1066 n I ec_h0 ec70422_1919_1_743 Bool.false (nat_lit 5949) (ec70422_1919_1_1068 n I ec_h0 ec70422_1919_1_125 ec70422_1919_1_519 ec70422_1919_1_524 ec70422_1919_1_555 (ec70422_1919_1_1062 n I ec_h0 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 86512)) (ec70422_1919_1_1168 n I ec_h0)) (ec70422_1919_1_1064 n I ec_h0 ec70422_1919_1_4 ec70422_1919_1_519 ec70422_1919_1_299 (ec70422_1919_1_1164 n I ec_h0)) ec70422_1919_1_667)) (ec70422_1919_1_1179 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_1217 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_939 ec70422_1919_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1083 n ec70422_1919_1_939 ec70422_1919_1_1041 Bool.false Bool.false (ec70422_1919_1_1079 n ec70422_1919_1_925 Bool.false (nat_lit 2) (ec70422_1919_1_1084 n ec70422_1919_1_547 ec70422_1919_1_128 ec70422_1919_1_632 ec70422_1919_1_702 (ec70422_1919_1_1080 n ec70422_1919_1_519 ec70422_1919_1_614 (nat_lit 594) (ec70422_1919_1_1162 n)) (ec70422_1919_1_1082 n ec70422_1919_1_65 ec70422_1919_1_688 (nat_lit 256) (ec70422_1919_1_1077 n ec70422_1919_1_444 ec70422_1919_1_65 (ec70422_1919_1_1027 n) (ec70422_1919_1_1139 n))) ec70422_1919_1_377)) (ec70422_1919_1_1199 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1218 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_986 ec70422_1919_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1191 n (ec70422_1919_1_1123 n ec70422_1919_1_1006 Bool.false (nat_lit 4) (ec70422_1919_1_1122 n (ec70422_1919_1_698 n) (ec70422_1919_1_703 n) ec70422_1919_1_659 ec70422_1919_1_962 (ec70422_1919_1_1119 n ec70422_1919_1_337 (ec70422_1919_1_698 n) (ec70422_1919_1_1023 n) (ec70422_1919_1_1158 n)) (ec70422_1919_1_1125 n (ec70422_1919_1_537 n) (ec70422_1919_1_434 n) ec70422_1919_1_719 ec70422_1919_1_689 (ec70422_1919_1_1142 n) (ec70422_1919_1_1152 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70422_1919_1_434 n) (ec70422_1919_1_434 n) (ec70422_1919_1_189 n) (ec70422_1919_1_698 n) (ec70422_1919_1_703 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1919_1_698 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec70422_1919_1_434 n) n ec70422_1919_1_125 (ec70422_1919_1_537 n) (ec70422_1919_1_434 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1919_1_537 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1919_1_604 n) (ec70422_1919_1_434 n) (ec70422_1919_1_604 n) (ec70422_1919_1_441 n ec70422_1919_1_125 (ec70422_1919_1_604 n) ec70422_1919_1_125 (ec70422_1919_1_604 n) (ec70422_1919_1_453 n) ec70422_1919_1_157 (ec70422_1919_1_627 n)) (ec70422_1919_1_453 n))) (ec70422_1919_1_183 n))))

omit [Fintype I] in
theorem ec70422_1919_1_1219 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_972 ec70422_1919_1_1022) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1185 n (ec70422_1919_1_1083 n ec70422_1919_1_971 ec70422_1919_1_887 Bool.false Bool.false (ec70422_1919_1_1079 n ec70422_1919_1_960 Bool.false (nat_lit 127) (ec70422_1919_1_1081 n (ec70422_1919_1_100 n) (ec70422_1919_1_515 n) ec70422_1919_1_728 ec70422_1919_1_676 (ec70422_1919_1_1080 n (ec70422_1919_1_55 n) ec70422_1919_1_714 (nat_lit 8) (ec70422_1919_1_1073 n ec70422_1919_1_482 (ec70422_1919_1_55 n) (ec70422_1919_1_1044 n) (ec70422_1919_1_1076 n))) (ec70422_1919_1_1077 n ec70422_1919_1_395 (ec70422_1919_1_515 n) (ec70422_1919_1_1016 n) (ec70422_1919_1_1145 n)) (ec70422_1919_1_378 n))) (ec70422_1919_1_1079 n ec70422_1919_1_790 Bool.false (nat_lit 767) (ec70422_1919_1_1081 n ec70422_1919_1_67 ec70422_1919_1_520 ec70422_1919_1_637 ec70422_1919_1_588 (ec70422_1919_1_1073 n ec70422_1919_1_213 ec70422_1919_1_67 (ec70422_1919_1_978 n) (ec70422_1919_1_1155 n)) (ec70422_1919_1_1077 n ec70422_1919_1_85 ec70422_1919_1_520 (ec70422_1919_1_612 n) (ec70422_1919_1_1161 n)) ec70422_1919_1_593)))

omit [Fintype I] in
theorem ec70422_1919_1_1220 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) ec70422_1919_1_1058 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_1054 ec70422_1919_1_1058) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) ↦ ec70422_1919_1_1121 n ec70422_1919_1_1054 ec70422_1919_1_1058 Bool.false Bool.true (ec70422_1919_1_1218 n)

omit [Fintype I] in
theorem ec70422_1919_1_1221 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → Not (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_486 n)) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (h : Not (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_486 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 714080256) ec70422_1919_1_144 (ec70422_1919_1_756 n) (Nat.add ec70422_1919_1_900 ec70422_1919_1_736) (ec70422_1919_1_862 n ec70422_1919_1_900 ec70422_1919_1_736 Bool.true Bool.true (ec70422_1919_1_862 n ec70422_1919_1_628 ec70422_1919_1_648 Bool.true Bool.false (ec70422_1919_1_851 n ec70422_1919_1_587 Bool.true (nat_lit 127) (ec70422_1919_1_874 n (ec70422_1919_1_90 n) ec70422_1919_1_174 ec70422_1919_1_403 ec70422_1919_1_314 (ec70422_1919_1_858 n (ec70422_1919_1_55 n) ec70422_1919_1_305 (nat_lit 262144) (ec70422_1919_1_819 n ec70422_1919_1_8 (ec70422_1919_1_55 n) ec70422_1919_1_346 (ec70422_1919_1_1034 n))) (ec70422_1919_1_877 n ec70422_1919_1_125 ec70422_1919_1_234 (nat_lit 524293) (ec70422_1919_1_1105 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3276820) ec70422_1919_1_133 (ec70422_1919_1_744 n) (Nat.add ec70422_1919_1_584 ec70422_1919_1_652) (ec70422_1919_1_90 n) ec70422_1919_1_174 (Nat.mul (nat_lit 262144) ec70422_1919_1_380) (Nat.mul (nat_lit 524293) ec70422_1919_1_270) (ec70422_1919_1_832 n (ec70422_1919_1_55 n) ec70422_1919_1_380 (nat_lit 262144) (ec70422_1919_1_794 n ec70422_1919_1_87 (ec70422_1919_1_55 n) (ec70422_1919_1_701 n) (ec70422_1919_1_792 n))) (ec70422_1919_1_826 n ec70422_1919_1_125 ec70422_1919_1_270 (nat_lit 524293) (ec70422_1919_1_781 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3276820)) (ec70422_1919_1_1095 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_779 n) ec70422_1919_1_584 ec70422_1919_1_652 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1919_1_779 n) (ec70422_1919_1_538 n) ec70422_1919_1_174 ec70422_1919_1_415 ec70422_1919_1_356 (ec70422_1919_1_826 n (ec70422_1919_1_515 n) ec70422_1919_1_329 (nat_lit 32768) (ec70422_1919_1_781 n ec70422_1919_1_61 (ec70422_1919_1_515 n) ec70422_1919_1_317 (ec70422_1919_1_1029 n))) (ec70422_1919_1_832 n ec70422_1919_1_125 ec70422_1919_1_262 (nat_lit 524293) (ec70422_1919_1_794 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3276820)) (ec70422_1919_1_1095 n))) (ec70422_1919_1_250 (ec70422_1919_1_909 n) ec70422_1919_1_916 (ec70422_1919_1_538 n) ec70422_1919_1_174 ec70422_1919_1_465 ec70422_1919_1_297 (ec70422_1919_1_946 n (ec70422_1919_1_515 n) ec70422_1919_1_394 (nat_lit 32768) (ec70422_1919_1_931 n ec70422_1919_1_88 (ec70422_1919_1_515 n) (ec70422_1919_1_680 n) (ec70422_1919_1_936 n))) (ec70422_1919_1_941 n ec70422_1919_1_125 ec70422_1919_1_255 (nat_lit 524293) (ec70422_1919_1_933 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456492)) (ec70422_1919_1_1106 n))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1919_1_935 n) ec70422_1919_1_540 ec70422_1919_1_727 Bool.true Bool.true (ec70422_1919_1_943 n (ec70422_1919_1_486 n) ec70422_1919_1_201 ec70422_1919_1_344 ec70422_1919_1_293 (ec70422_1919_1_933 n ec70422_1919_1_58 (ec70422_1919_1_486 n) ec70422_1919_1_295 (ec70422_1919_1_1057 n)) (ec70422_1919_1_981 n (nat_lit 10) (ec70422_1919_1_1129 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW (ec70422_1919_1_486 n) ec70422_1919_1_502 ec70422_1919_1_201 (ec70422_1919_1_514 (ec70422_1919_1_486 n) h) ec70422_1919_1_897)) (ec70422_1919_1_943 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1919_1_515 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1919_1_486 n) ec70422_1919_1_206) ec70422_1919_1_462 ec70422_1919_1_553 (ec70422_1919_1_941 n (ec70422_1919_1_515 n) ec70422_1919_1_383 (nat_lit 65536) (ec70422_1919_1_933 n ec70422_1919_1_88 (ec70422_1919_1_515 n) (ec70422_1919_1_680 n) (ec70422_1919_1_936 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1919_1_935 n) (ec70422_1919_1_486 n) ec70422_1919_1_206 ec70422_1919_1_357 ec70422_1919_1_311 (ec70422_1919_1_931 n ec70422_1919_1_58 (ec70422_1919_1_486 n) ec70422_1919_1_295 (ec70422_1919_1_1057 n)) (ec70422_1919_1_981 n (nat_lit 1048576) (ec70422_1919_1_1129 n))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec70422_1919_1_486 n)).2.1 (ec70422_1919_1_271 n)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1919_1_779 n) ec70422_1919_1_607 Bool.false (nat_lit 32767) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1919_1_779 n) (ec70422_1919_1_100 n) (ec70422_1919_1_515 n) ec70422_1919_1_446 ec70422_1919_1_290 (ec70422_1919_1_826 n (ec70422_1919_1_55 n) ec70422_1919_1_407 (nat_lit 8) (ec70422_1919_1_781 n ec70422_1919_1_87 (ec70422_1919_1_55 n) (ec70422_1919_1_701 n) (ec70422_1919_1_792 n))) (ec70422_1919_1_794 n ec70422_1919_1_61 (ec70422_1919_1_515 n) ec70422_1919_1_317 (ec70422_1919_1_1029 n)) (ec70422_1919_1_378 n))))))) (ec70422_1919_1_851 n ec70422_1919_1_616 Bool.false (nat_lit 262143) (ec70422_1919_1_879 n ec70422_1919_1_202 ec70422_1919_1_543 ec70422_1919_1_284 ec70422_1919_1_447 (ec70422_1919_1_858 n ec70422_1919_1_125 ec70422_1919_1_228 (nat_lit 425) (ec70422_1919_1_819 n (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 714080256)) (ec70422_1919_1_1086 n))) (ec70422_1919_1_877 n ec70422_1919_1_520 ec70422_1919_1_412 (nat_lit 128) (ec70422_1919_1_841 n ec70422_1919_1_91 ec70422_1919_1_520 (ec70422_1919_1_498 n) (ec70422_1919_1_807 n))) ec70422_1919_1_1177))) (ec70422_1919_1_862 n ec70422_1919_1_430 ec70422_1919_1_622 Bool.true Bool.false (ec70422_1919_1_851 n ec70422_1919_1_313 Bool.true (nat_lit 44301695) (ec70422_1919_1_874 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1919_1_806 n)) (ec70422_1919_1_1105 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70422_1919_1_851 n ec70422_1919_1_585 Bool.false (nat_lit 33554431) (ec70422_1919_1_879 n ec70422_1919_1_520 (ec70422_1919_1_55 n) ec70422_1919_1_427 ec70422_1919_1_363 (ec70422_1919_1_819 n ec70422_1919_1_91 ec70422_1919_1_520 (ec70422_1919_1_498 n) (ec70422_1919_1_807 n)) (ec70422_1919_1_841 n ec70422_1919_1_8 (ec70422_1919_1_55 n) ec70422_1919_1_346 (ec70422_1919_1_1034 n)) (ec70422_1919_1_1148 n hn))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1919_1_1222 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_486 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE ec70422_1919_1_502 (ec70422_1919_1_486 n)) (ec70422_1919_1_1221 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1223 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → ∀ (p : Nat), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec70422_1919_1_330 n)) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1919_1_466 n) → @LE.le.{0} Real Real.instLE (ec70422_1919_1_466 n) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_486 n) (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec70422_1919_1_249 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.atScale_explicit I ec_h0 m p (ec70422_1919_1_330 n) (ec70422_1919_1_486 n) (ec70422_1919_1_466 n) (ec70422_1919_1_249 n) (ec70422_1919_1_1222 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1224 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) ec70422_1919_1_1134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_1072 ec70422_1919_1_1134) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1919_1_1083 n ec70422_1919_1_1072 ec70422_1919_1_1134 Bool.true Bool.false (ec70422_1919_1_1219 n)

omit [Fintype I] in
theorem ec70422_1919_1_1235 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_1040 ec70422_1919_1_1092) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1193 n (ec70422_1919_1_1217 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1245 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1075 n) (Nat.add ec70422_1919_1_1072 ec70422_1919_1_1134) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1224 n (ec70422_1919_1_1235 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1248 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) (ec70422_1919_1_55 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_491 ec70422_1919_1_156) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1159 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1249 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1063 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1251 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_491 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1062 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1252 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1069 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1253 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) Bool.false :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1068 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1254 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) Bool.true :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1067 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1255 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.add k l) Bool.false :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1070 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1256 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_381 (ec70422_1919_1_1020 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1150 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1257 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) ec70422_1919_1_483 (ec70422_1919_1_1042 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1137 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1258 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 86512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 86512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 86512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1919_1_491 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1064 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1259 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1919_1_1065 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1071 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1261 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1065 n I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1066 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1262 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1919_1_519) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1919_1_491 ec70422_1919_1_4) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_1167 n I ec_h0

omit [Fintype I] in
theorem ec70422_1919_1_1265 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → Not (@LE.le.{0} Real Real.instLE (ec70422_1919_1_116 I ec_h0) (ec70422_1919_1_486 n)) → False :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1919_1_116 I ec_h0) (ec70422_1919_1_486 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 86512) ec70422_1919_1_491 (ec70422_1919_1_1052 n I ec_h0) (Nat.add ec70422_1919_1_1103 ec70422_1919_1_1127) (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_1103 ec70422_1919_1_1127 Bool.true Bool.true (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_987 ec70422_1919_1_1045 Bool.true Bool.false (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_914 ec70422_1919_1_594 Bool.false Bool.true (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_896 Bool.false (nat_lit 255) (ec70422_1919_1_1255 n I ec_h0 (ec70422_1919_1_1246 I ec_h0) (ec70422_1919_1_55 n) ec70422_1919_1_665 ec70422_1919_1_605 (ec70422_1919_1_1251 n I ec_h0 ec70422_1919_1_286 (ec70422_1919_1_1246 I ec_h0) (ec70422_1919_1_1007 n) (ec70422_1919_1_1256 n I ec_h0)) (ec70422_1919_1_1248 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec70422_1919_1_1247 I ec_h0) n hi (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1919_1_486 n) (ec70422_1919_1_1247 I ec_h0) (ec70422_1919_1_271 n) (ec70422_1919_1_1264 n I ec_h0 h))))) (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_559 Bool.true (nat_lit 5949) (ec70422_1919_1_1254 n I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1919_1_125 (nat_lit 0) ec70422_1919_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1919_1_1250 n I ec_h0)) (ec70422_1919_1_1258 n I ec_h0 (nat_lit 1) ec70422_1919_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 86512)) (ec70422_1919_1_1168 n I ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec70422_1919_1_1215 n I ec_h0)) (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_1046 ec70422_1919_1_1049 Bool.false Bool.true (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_1014 ec70422_1919_1_912 Bool.false Bool.false (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_1009 Bool.false (nat_lit 1791) (ec70422_1919_1_1253 n I ec_h0 ec70422_1919_1_353 ec70422_1919_1_67 ec70422_1919_1_969 ec70422_1919_1_677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1919_1_1250 n I ec_h0) ec70422_1919_1_130 ec70422_1919_1_65 ec70422_1919_1_716 ec70422_1919_1_713 (ec70422_1919_1_1259 n I ec_h0 ec70422_1919_1_72 ec70422_1919_1_683 (nat_lit 1) (ec70422_1919_1_1251 n I ec_h0 ec70422_1919_1_451 ec70422_1919_1_72 (ec70422_1919_1_1260 n I ec_h0) (ec70422_1919_1_1257 n I ec_h0))) (ec70422_1919_1_1251 n I ec_h0 ec70422_1919_1_483 ec70422_1919_1_65 (ec70422_1919_1_1263 n I ec_h0) (ec70422_1919_1_1249 n I ec_h0))) (ec70422_1919_1_1258 n I ec_h0 ec70422_1919_1_381 ec70422_1919_1_67 (ec70422_1919_1_1020 n I ec_h0) (ec70422_1919_1_1144 n I ec_h0)) ec70422_1919_1_375)) (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_898 Bool.false (nat_lit 1791) (ec70422_1919_1_1253 n I ec_h0 ec70422_1919_1_519 ec70422_1919_1_72 ec70422_1919_1_544 ec70422_1919_1_697 (ec70422_1919_1_1262 n I ec_h0) (ec70422_1919_1_1258 n I ec_h0 ec70422_1919_1_451 ec70422_1919_1_72 (ec70422_1919_1_1260 n I ec_h0) (ec70422_1919_1_1257 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))) (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_926 ec70422_1919_1_1017 Bool.false Bool.true (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_920 Bool.false (nat_lit 6) (ec70422_1919_1_1255 n I ec_h0 ec70422_1919_1_547 ec70422_1919_1_128 ec70422_1919_1_567 ec70422_1919_1_726 (ec70422_1919_1_1259 n I ec_h0 ec70422_1919_1_519 ec70422_1919_1_544 (nat_lit 594) (ec70422_1919_1_1262 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1919_1_1250 n I ec_h0) ec70422_1919_1_65 ec70422_1919_1_704 (nat_lit 256) (ec70422_1919_1_1258 n I ec_h0 ec70422_1919_1_483 ec70422_1919_1_65 (ec70422_1919_1_1263 n I ec_h0) (ec70422_1919_1_1249 n I ec_h0))) ec70422_1919_1_377)) (ec70422_1919_1_1252 n I ec_h0 ec70422_1919_1_906 ec70422_1919_1_904 Bool.false Bool.true (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_870 Bool.false (nat_lit 1791) (ec70422_1919_1_1255 n I ec_h0 ec70422_1919_1_520 (ec70422_1919_1_55 n) ec70422_1919_1_638 ec70422_1919_1_605 (ec70422_1919_1_1251 n I ec_h0 ec70422_1919_1_245 ec70422_1919_1_520 (ec70422_1919_1_970 n) (ec70422_1919_1_1154 n I ec_h0)) (ec70422_1919_1_1248 n I ec_h0) (ec70422_1919_1_1148 n hn))) (ec70422_1919_1_1261 n I ec_h0 ec70422_1919_1_850 Bool.true (nat_lit 255) (ec70422_1919_1_1254 n I ec_h0 (ec70422_1919_1_515 n) (ec70422_1919_1_1246 I ec_h0) ec70422_1919_1_573 ec70422_1919_1_663 (ec70422_1919_1_1251 n I ec_h0 ec70422_1919_1_82 (ec70422_1919_1_515 n) ec70422_1919_1_706 (ec70422_1919_1_1160 n I ec_h0)) (ec70422_1919_1_1258 n I ec_h0 ec70422_1919_1_286 (ec70422_1919_1_1246 I ec_h0) (ec70422_1919_1_1007 n) (ec70422_1919_1_1256 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec70422_1919_1_486 n) (ec70422_1919_1_1247 I ec_h0) (ec70422_1919_1_1264 n I ec_h0 h) (ec70422_1919_1_1149 n hn)))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1919_1_1266 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (ec70422_1919_1_116 I ec_h0) (ec70422_1919_1_486 n) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70422_1919_1_116 I ec_h0) (ec70422_1919_1_486 n)) (ec70422_1919_1_1265 n I ec_h0 hn hi)

omit [Fintype I] in
theorem ec70422_1919_1_1267 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT (ec70422_1919_1_686 n) (ec70422_1919_1_515 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36784) ec70422_1919_1_497 (ec70422_1919_1_1053 n) (Nat.add ec70422_1919_1_1072 ec70422_1919_1_1134) (ec70422_1919_1_686 n) (ec70422_1919_1_515 n) (Nat.add ec70422_1919_1_546 ec70422_1919_1_644) (ec70422_1919_1_518 ec70422_1919_1_395) (ec70422_1919_1_1078 n (ec70422_1919_1_288 n) ec70422_1919_1_550 ec70422_1919_1_546 ec70422_1919_1_644 (ec70422_1919_1_1077 n ec70422_1919_1_28 (ec70422_1919_1_288 n) ec70422_1919_1_306 (ec70422_1919_1_1165 n)) (ec70422_1919_1_1082 n ec70422_1919_1_519 ec70422_1919_1_611 (nat_lit 2) (ec70422_1919_1_1163 n))) (ec70422_1919_1_1073 n ec70422_1919_1_395 (ec70422_1919_1_515 n) (ec70422_1919_1_1016 n) (ec70422_1919_1_1145 n)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec70422_1919_1_1245 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1268 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1919_1_486 n) (ec70422_1919_1_323 n) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1919_1_486 n) (ec70422_1919_1_323 n)) (ec70422_1919_1_515 n) (ec70422_1919_1_686 n) (ec70422_1919_1_106 (nat_lit 2) (ec70422_1919_1_486 n) (ec70422_1919_1_221 n) (ec70422_1919_1_1149 n hn)) (ec70422_1919_1_1267 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1269 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT (ec70422_1919_1_323 n) (ec70422_1919_1_486 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_496 n (ec70422_1919_1_323 n) (ec70422_1919_1_1268 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1271 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.add ec70422_1919_1_554 ec70422_1919_1_602) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1120 n (ec70422_1919_1_323 n) (ec70422_1919_1_486 n) ec70422_1919_1_554 ec70422_1919_1_602 (ec70422_1919_1_1124 n (ec70422_1919_1_221 n) ec70422_1919_1_522 (nat_lit 4) (ec70422_1919_1_1119 n (nat_lit 1) (ec70422_1919_1_221 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 805306744)) (ec70422_1919_1_1175 n))) (ec70422_1919_1_1172 n) (ec70422_1919_1_1269 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1272 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1919_1_1117 n) (Nat.mul (Nat.succ (nat_lit 1)) ec70422_1919_1_771) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1919_1_1123 n ec70422_1919_1_771 Bool.true (nat_lit 1) (ec70422_1919_1_1271 n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1273 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → ∀ (p : Nat), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec70422_1919_1_330 n)) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1919_1_466 n) → @LE.le.{0} Real Real.instLE (ec70422_1919_1_466 n) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_486 n) (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec70422_1919_1_249 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (p : Nat) ↦ ec70422_1919_1_1223 n m I ec_h0 hn p (ec70422_1919_1_1266 n I ec_h0 hn hi)

omit [Fintype I] in
theorem ec70422_1919_1_1274 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → ∀ (p : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70422_1919_1_466 n) → @LE.le.{0} Real Real.instLE (ec70422_1919_1_466 n) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_486 n) (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec70422_1919_1_249 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (p : Nat) ↦ ec70422_1919_1_1273 n m I ec_h0 hn hi p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.L_le n hn)

omit [Fintype I] in
theorem ec70422_1919_1_1275 :
    ∀ (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → ∀ (p : Nat), @LE.le.{0} Real Real.instLE (ec70422_1919_1_466 n) (ec70422_1919_1_486 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_486 n) (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec70422_1919_1_249 n) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70422_1919_1_249 n) (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.AtScale I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec70422_1919_1_330 n) (ec70422_1919_1_466 n) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec70422_1919_1_249 n)) :=
  fun (n : Real) (m : Nat) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (p : Nat) ↦ ec70422_1919_1_1274 n m I ec_h0 hn hi p ((by (try delta OAI.NumberTheory.Vojta.Geometry.Jacobian.moveCost); exact (@le_of_lt.{0} Real ec70422_1919_1_24 ec70422_1919_1_131 (ec70422_1919_1_951 n) (@lt_add_of_lt_of_pos.{0} Real ec70422_1919_1_2 ec70422_1919_1_24 _ (ec70422_1919_1_641 n) ec70422_1919_1_131 (ec70422_1919_1_698 n) (@ec70422_1919_1_96 (ec70422_1919_1_434 n) (ec70422_1919_1_434 n) ec70422_1919_1_24 ec70422_1919_1_84 (ec70422_1919_1_1047 n hn) (ec70422_1919_1_1047 n hn)) (@ec70422_1919_1_96 ec70422_1919_1_178 (ec70422_1919_1_434 n) ec70422_1919_1_24 ec70422_1919_1_84 (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec70422_1919_1_178 (nat_lit 4) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@ec70422_1919_1_142 ec70422_1919_1_178 (nat_lit 4) (@Eq.refl.{1} Real (ec70422_1919_1_22 (ec70422_1919_1_1 ec70422_1919_1_148 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2)))))) (@Eq.refl.{1} Bool (ec70422_1919_1_124 (nat_lit 4)))) (ec70422_1919_1_1047 n hn))))))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n r : ℝ} {u : LabelData I A}
local notation "s" => (C.m + 1 : ℕ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_787 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_288 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_791 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_793 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_288 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_795 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_798 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_799 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_803 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k : Nat) («s» : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ n_1) k) «s» :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_805 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_806 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_811 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_813 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_814 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_815 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_818 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_819 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_820 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_821 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_790 I A C n r ℓ) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_790 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23433_2402_1_790 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_823 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_784 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_847 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) ec23433_2402_1_109 (ec23433_2402_1_714 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_736 I A C r ℓ ec23433_2402_1_109 (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_714 I A C r ℓ) (ec23433_2402_1_739 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_854 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)) (ec23433_2402_1_437 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_127 ec23433_2402_1_60) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_738 I A C r ℓ ec23433_2402_1_60 (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_675 I A C r ℓ) (ec23433_2402_1_847 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_855 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) ec23433_2402_1_60 (ec23433_2402_1_675 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_736 I A C r ℓ ec23433_2402_1_60 (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_675 I A C r ℓ) (ec23433_2402_1_847 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_858 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_280 (ec23433_2402_1_771 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_280 ec23433_2402_1_46 (ec23433_2402_1_771 I A C n r ℓ) (ec23433_2402_1_791 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_859 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ (ec23433_2402_1_396 I A C r ℓ).1 ((ec23433_2402_1_226 I A C).1 (ec23433_2402_1_852 I A ec_h0 ec_h2 C n r h)) (ec23433_2402_1_693 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_862 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_265 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ (ec23433_2402_1_396 I A C r ℓ).2.2.2.2.2.2.2.2.2.2.1 (ec23433_2402_1_859 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_864 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) ec23433_2402_1_24 (ec23433_2402_1_489 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_736 I A C r ℓ ec23433_2402_1_24 (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_489 I A C r ℓ) (ec23433_2402_1_855 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_867 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_261 (ec23433_2402_1_768 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_261 ec23433_2402_1_44 (ec23433_2402_1_768 I A C n r ℓ) (ec23433_2402_1_858 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_873 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_249 (ec23433_2402_1_760 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_249 ec23433_2402_1_50 (ec23433_2402_1_760 I A C n r ℓ) (ec23433_2402_1_867 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_879 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_241 (ec23433_2402_1_754 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_241 (ec23433_2402_1_11 n) (ec23433_2402_1_754 I A C r ℓ) (ec23433_2402_1_873 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_882 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_220 (ec23433_2402_1_747 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_220 ec23433_2402_1_247 (ec23433_2402_1_747 I A C r ℓ) (ec23433_2402_1_879 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_885 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_210 (ec23433_2402_1_726 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_210 (ec23433_2402_1_286 I A C) (ec23433_2402_1_726 I A C r ℓ) (ec23433_2402_1_882 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_891 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_197 (ec23433_2402_1_698 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_197 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_698 I A C r ℓ) (ec23433_2402_1_885 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_894 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_164 (ec23433_2402_1_677 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_164 (ec23433_2402_1_134 I A C) (ec23433_2402_1_677 I A C r ℓ) (ec23433_2402_1_891 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_895 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (ec23433_2402_1_134 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_288 ec23433_2402_1_164) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_164 (ec23433_2402_1_134 I A C) (ec23433_2402_1_677 I A C r ℓ) (ec23433_2402_1_891 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_900 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_149 (ec23433_2402_1_663 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_149 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_663 I A C r ℓ) (ec23433_2402_1_894 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_906 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_99 (ec23433_2402_1_600 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_99 (ec23433_2402_1_284 I A C) (ec23433_2402_1_600 I A C r ℓ) (ec23433_2402_1_900 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_910 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_79 ec23433_2402_1_373 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_79 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_373 (ec23433_2402_1_906 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_914 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23433_2402_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_288 ec23433_2402_1_1) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_1 ec23433_2402_1_253 ec23433_2402_1_168 (ec23433_2402_1_910 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_915 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) ec23433_2402_1_1 ec23433_2402_1_168 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_795 I A C n r ℓ ec23433_2402_1_1 ec23433_2402_1_253 ec23433_2402_1_168 (ec23433_2402_1_910 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_916 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) ec23433_2402_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_288 ec23433_2402_1_1) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_1 ec23433_2402_1_253 ec23433_2402_1_168 (ec23433_2402_1_910 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_929 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_299) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_784 I A C n r ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_784 I A C n r ℓ)) (ec23433_2402_1_787 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968)) (ec23433_2402_1_915 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_930 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_299) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_929 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_940 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 817)) ec23433_2402_1_324) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_324 Bool.true (nat_lit 817) (ec23433_2402_1_930 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_948 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec23433_2402_1_11 n) (ec23433_2402_1_134 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_476 ec23433_2402_1_393) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_819 I A C n r ℓ (ec23433_2402_1_11 n) (ec23433_2402_1_134 I A C) ec23433_2402_1_476 ec23433_2402_1_393 (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_241 (ec23433_2402_1_11 n) (ec23433_2402_1_754 I A C r ℓ) (ec23433_2402_1_873 I A C n r ℓ)) (ec23433_2402_1_895 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_950 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_354 ec23433_2402_1_547) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_354 ec23433_2402_1_547 Bool.true Bool.false (ec23433_2402_1_940 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_958 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_44 ec23433_2402_1_253 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_332 ec23433_2402_1_505) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_805 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_44 ec23433_2402_1_332 ec23433_2402_1_505 (ec23433_2402_1_914 I A C n r ℓ) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_261 ec23433_2402_1_44 (ec23433_2402_1_768 I A C n r ℓ) (ec23433_2402_1_858 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_959 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_332 ec23433_2402_1_505) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_958 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_964 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE ec23433_2402_1_256 ec23433_2402_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_341 ec23433_2402_1_517) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_819 I A C n r ℓ ec23433_2402_1_256 ec23433_2402_1_89 ec23433_2402_1_341 ec23433_2402_1_517 (ec23433_2402_1_811 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_332 (nat_lit 594) (ec23433_2402_1_914 I A C n r ℓ)) (ec23433_2402_1_806 I A C n r ℓ ec23433_2402_1_46 ec23433_2402_1_506 (nat_lit 256) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_280 ec23433_2402_1_46 (ec23433_2402_1_771 I A C n r ℓ) (ec23433_2402_1_791 I A C n r ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_965 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_341 ec23433_2402_1_517) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_964 I A C n r ℓ ec23433_2402_1_188

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_973 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 255)) ec23433_2402_1_577) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_577 Bool.false (nat_lit 255) (ec23433_2402_1_959 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_982 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_634 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_594 ec23433_2402_1_634) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_594 ec23433_2402_1_634 Bool.false Bool.true (ec23433_2402_1_965 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_987 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_627 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_588 ec23433_2402_1_627) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_588 ec23433_2402_1_627 Bool.false Bool.false (ec23433_2402_1_973 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_991 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_286 I A C) (ec23433_2402_1_174 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_436 ec23433_2402_1_410) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_815 I A C n r ℓ (ec23433_2402_1_286 I A C) (ec23433_2402_1_174 I A C) ec23433_2402_1_436 ec23433_2402_1_410 (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_210 (ec23433_2402_1_286 I A C) (ec23433_2402_1_726 I A C r ℓ) (ec23433_2402_1_882 I A C n r ℓ)) (ec23433_2402_1_806 I A C n r ℓ (ec23433_2402_1_134 I A C) ec23433_2402_1_393 (nat_lit 4) (ec23433_2402_1_895 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_992 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_436 ec23433_2402_1_410) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_991 I A C n r ℓ (ec23433_2402_1_232 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_994 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_286 I A C) (ec23433_2402_1_204 r ℓ)) (Nat.add ec23433_2402_1_428 ec23433_2402_1_379) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_820 I A C n r ℓ (ec23433_2402_1_286 I A C) (ec23433_2402_1_204 r ℓ) ec23433_2402_1_428 ec23433_2402_1_379 (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_210 (ec23433_2402_1_286 I A C) (ec23433_2402_1_726 I A C r ℓ) (ec23433_2402_1_882 I A C n r ℓ)) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_149 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_663 I A C r ℓ) (ec23433_2402_1_894 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_998 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 31)) ec23433_2402_1_584) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_584 Bool.false (nat_lit 31) (ec23433_2402_1_992 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1008 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_629 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_591 ec23433_2402_1_629) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_591 ec23433_2402_1_629 Bool.false Bool.false (ec23433_2402_1_998 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1018 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_284 I A C) (ec23433_2402_1_176 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_413 ec23433_2402_1_367) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_805 I A C n r ℓ (ec23433_2402_1_176 I A C) (ec23433_2402_1_284 I A C) ec23433_2402_1_413 ec23433_2402_1_367 (ec23433_2402_1_811 I A C n r ℓ (ec23433_2402_1_134 I A C) ec23433_2402_1_401 (nat_lit 12) (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_164 (ec23433_2402_1_134 I A C) (ec23433_2402_1_677 I A C r ℓ) (ec23433_2402_1_891 I A C n r ℓ))) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_99 (ec23433_2402_1_284 I A C) (ec23433_2402_1_600 I A C r ℓ) (ec23433_2402_1_900 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1019 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_413 ec23433_2402_1_367) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1018 I A C n r ℓ (ec23433_2402_1_231 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1021 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_284 I A C) (ec23433_2402_1_204 r ℓ))) (Nat.add ec23433_2402_1_362 ec23433_2402_1_380) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_799 I A C n r ℓ (ec23433_2402_1_284 I A C) (ec23433_2402_1_204 r ℓ) ec23433_2402_1_362 ec23433_2402_1_380 (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_99 (ec23433_2402_1_284 I A C) (ec23433_2402_1_600 I A C r ℓ) (ec23433_2402_1_900 I A C n r ℓ)) (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_149 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_663 I A C r ℓ) (ec23433_2402_1_894 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1024 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_460 I A C r ℓ) ec23433_2402_1_260) (Nat.add ec23433_2402_1_417 ec23433_2402_1_351) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_820 I A C n r ℓ (ec23433_2402_1_460 I A C r ℓ) ec23433_2402_1_260 ec23433_2402_1_417 ec23433_2402_1_351 (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_197 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_698 I A C r ℓ) (ec23433_2402_1_885 I A C n r ℓ)) (ec23433_2402_1_806 I A C n r ℓ ec23433_2402_1_253 ec23433_2402_1_315 (nat_lit 1) (ec23433_2402_1_916 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1026 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 31)) ec23433_2402_1_560) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_560 Bool.false (nat_lit 31) (ec23433_2402_1_1019 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1029 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_784 I A C n r ℓ) (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_349 → @Eq.{1} Real (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_419 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_552 ec23433_2402_1_349) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_805 I A C n r ℓ (ec23433_2402_1_419 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_552 ec23433_2402_1_349 (ec23433_2402_1_1021 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1033 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_705 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_569 ec23433_2402_1_705) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_569 ec23433_2402_1_705 Bool.false Bool.false (ec23433_2402_1_1026 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1039 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23433_2402_1_458 I A C r ℓ)) (ec23433_2402_1_296 ec23433_2402_1_79) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13968) ec23433_2402_1_288 (Nat.add (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) (Nat.mul (Nat.succ n_1) (Nat.add (ec23433_2402_1_296 ec23433_2402_1_79) (Nat.add ec23433_2402_1_417 ec23433_2402_1_351))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) Bool.true → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) (Nat.add ec23433_2402_1_417 ec23433_2402_1_351) (ec23433_2402_1_296 ec23433_2402_1_79) (ec23433_2402_1_1024 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1044 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_253 ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_302 ec23433_2402_1_315) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_805 I A C n r ℓ ec23433_2402_1_83 ec23433_2402_1_253 ec23433_2402_1_302 ec23433_2402_1_315 (ec23433_2402_1_793 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968)) (ec23433_2402_1_915 I A C n r ℓ)) (ec23433_2402_1_916 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1045 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_302 ec23433_2402_1_315) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1044 I A C n r ℓ ec23433_2402_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1050 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 817)) ec23433_2402_1_542) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_542 Bool.false (nat_lit 817) (ec23433_2402_1_1045 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1053 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_422 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_411 ec23433_2402_1_570) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_815 I A C n r ℓ (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_422 I A C r ℓ) ec23433_2402_1_411 ec23433_2402_1_570 (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_197 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_698 I A C r ℓ) (ec23433_2402_1_885 I A C n r ℓ)) (ec23433_2402_1_994 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1059 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_411 ec23433_2402_1_570) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1053 I A C n r ℓ (ec23433_2402_1_862 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1061 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 31)) ec23433_2402_1_661) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_661 Bool.false (nat_lit 31) (ec23433_2402_1_1059 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1068 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_591 ec23433_2402_1_629) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1008 I A C n r ℓ (ec23433_2402_1_803 I A C n r ℓ ec23433_2402_1_621 Bool.false (nat_lit 255) (ec23433_2402_1_805 I A C n r ℓ ec23433_2402_1_50 ec23433_2402_1_247 ec23433_2402_1_487 ec23433_2402_1_442 (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_249 ec23433_2402_1_50 (ec23433_2402_1_760 I A C n r ℓ) (ec23433_2402_1_867 I A C n r ℓ)) (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_220 ec23433_2402_1_247 (ec23433_2402_1_747 I A C r ℓ) (ec23433_2402_1_879 I A C n r ℓ)) ec23433_2402_1_285))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1077 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_458 I A C r ℓ) (ec23433_2402_1_419 I A C r ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_552 ec23433_2402_1_349) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1029 I A C n r ℓ (ec23433_2402_1_787 I A C n r ℓ ec23433_2402_1_79 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_373 (ec23433_2402_1_906 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1088 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13968) ec23433_2402_1_288 (Nat.add (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) (Nat.mul (Nat.succ n_1) (Nat.add (ec23433_2402_1_296 ec23433_2402_1_79) (Nat.add ec23433_2402_1_417 ec23433_2402_1_351))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) Bool.true → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1039 I A C n r ℓ (ec23433_2402_1_793 I A C n r ℓ ec23433_2402_1_79 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_373 (ec23433_2402_1_906 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1089 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13968) ec23433_2402_1_288 (Nat.add (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) (Nat.mul (Nat.succ (nat_lit 31)) (Nat.add (ec23433_2402_1_296 ec23433_2402_1_79) (Nat.add ec23433_2402_1_417 ec23433_2402_1_351))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) Bool.true → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1088 I A C n r ℓ (nat_lit 31)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1090 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) Bool.true → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_549 I A C r ℓ) (ec23433_2402_1_458 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1089 I A C n r ℓ (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1098 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_354 ec23433_2402_1_547) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_950 I A C n r ℓ (ec23433_2402_1_1050 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1108 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_569 ec23433_2402_1_705) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1033 I A C n r ℓ (ec23433_2402_1_1068 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1113 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_594 ec23433_2402_1_634) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_982 I A C n r ℓ (ec23433_2402_1_1098 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1115 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_743 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_708 ec23433_2402_1_743) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_708 ec23433_2402_1_743 Bool.true Bool.false (ec23433_2402_1_1113 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1123 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_708 ec23433_2402_1_743) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1115 I A C n r ℓ (ec23433_2402_1_1108 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1125 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) ec23433_2402_1_843 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_784 I A C n r ℓ) (Nat.add ec23433_2402_1_810 ec23433_2402_1_843) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_823 I A C n r ℓ ec23433_2402_1_810 ec23433_2402_1_843 Bool.true Bool.false (ec23433_2402_1_1123 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1222 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_127 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_737 I A C r ℓ

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

@[reducible] noncomputable def ec97860_945_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec97860_945_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec97860_945_1_2

@[reducible] noncomputable def ec97860_945_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec97860_945_1_8

@[reducible] noncomputable def ec97860_945_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec97860_945_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec97860_945_1_65 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596465346753247938176445455728640))

@[reducible] noncomputable def ec97860_945_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1040) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1040) (nat_lit 1) ec97860_945_1_26 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1040))

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


