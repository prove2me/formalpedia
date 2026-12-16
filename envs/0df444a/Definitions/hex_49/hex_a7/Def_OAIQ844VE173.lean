-- Prove2me | Definitions.hex_49.hex_a7.Def_OAIQ844VE173
-- name    : OAIQ844VE173
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:38.950166+00:00
-- url     : https://prove2.me/theorems/49a7c451-b4a0-58a2-b39b-76ee6c7325a1
-- title:
--   Definitions bundle OAIQ844VE173 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 227 declarations of OpenAI's Lean: 45 definitions and 182 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_5092_1_434`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_434`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_509`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_675`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_405`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_408`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_411`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_435`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_460`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_489`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_513`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_519`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_535`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_541`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_542`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_549`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_552`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_553`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_645`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_650`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_652`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_678`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_682`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_686`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_690`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_722`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_727`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_745`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_747`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_753`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_758`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_783`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_817`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_834`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_859`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_9062_1_884`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_3569_1_0` and 5 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE148`, `OAIQ844VE151`, `OAIQ844VE152`, `OAIQ844VE153`, `OAIQ844VE154`, `OAIQ844VE155` and `OAIQ844VE158` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE189`, `OAIQ844VE191`, `OAIQ844VE192`, `OAIQ844VE193`, `OAIQ844VE194`, `OAIQ844VE195`, `OAIQ844VE196`, `OAIQ844VE197` and `OAIQ844VE199`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8c.hex_be.Def_OAIQ844VE148
import Definitions.hex_ee.hex_3c.Def_OAIQ844VE151
import Definitions.hex_55.hex_70.Def_OAIQ844VE152
import Definitions.hex_61.hex_3c.Def_OAIQ844VE153
import Definitions.hex_cf.hex_27.Def_OAIQ844VE154
import Definitions.hex_4c.hex_c8.Def_OAIQ844VE155
import Definitions.hex_52.hex_52.Def_OAIQ844VE158

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_5092_1_434 :
    Nat :=
  ec48127_5092_1_12 ec48127_5092_1_420

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_434 :
    Nat :=
  Nat.add ec48127_8529_1_277 ec48127_8529_1_336

omit g in
@[reducible] noncomputable def ec48127_8529_1_509 :
    Nat :=
  Nat.add ec48127_8529_1_434 ec48127_8529_1_166

omit g in
@[reducible] noncomputable def ec48127_8529_1_675 :
    Nat :=
  Nat.add ec48127_8529_1_370 ec48127_8529_1_509

omit g in
theorem ec48127_8529_1_1417 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_574 ec48127_8529_1_603) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1280 B K H a J i (ec48127_8529_1_1240 B K H a J i)

omit g in
theorem ec48127_8529_1_1418 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_576 ec48127_8529_1_602) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1281 B K H a J i (ec48127_8529_1_1241 B K H a J i)

omit g in
theorem ec48127_8529_1_1419 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_574 ec48127_8529_1_603) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1417 B K H a J i (ec48127_8529_1_74 B K H g)

omit g in
theorem ec48127_8529_1_1420 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_576 ec48127_8529_1_602) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1418 B K H a J i (ec48127_8529_1_74 B K H g)

omit g in
theorem ec48127_8529_1_1426 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_8529_1_845) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_845 Bool.false (nat_lit 819199) (ec48127_8529_1_1420 B K H a g J i)

omit g in
theorem ec48127_8529_1_1427 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_8529_1_843) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_843 Bool.false (nat_lit 819199) (ec48127_8529_1_1419 B K H a g J i)

omit g in
theorem ec48127_8529_1_1436 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_855 ec48127_8529_1_861) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_855 ec48127_8529_1_861 Bool.false Bool.false (ec48127_8529_1_1426 B K H a g J i)

omit g in
theorem ec48127_8529_1_1471 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_708 ec48127_8529_1_851) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1463 B K H a J i (ec48127_8529_1_1122 B K H g)

omit g in
theorem ec48127_8529_1_1475 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 74)) ec48127_8529_1_925) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_925 Bool.true (nat_lit 74) (ec48127_8529_1_1471 B K H a g J i)

omit g in
theorem ec48127_8529_1_1494 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_723 ec48127_8529_1_828) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1480 B K H a J i (ec48127_8529_1_1122 B K H g)

omit g in
theorem ec48127_8529_1_1500 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_8529_1_917) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_917 Bool.true (nat_lit 819199) (ec48127_8529_1_1494 B K H a g J i)

omit g in
theorem ec48127_8529_1_1507 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_579 ec48127_8529_1_852) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1356 B K H a J i (ec48127_8529_1_1427 B K H a g J i)

omit g in
theorem ec48127_8529_1_1532 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_855 ec48127_8529_1_861) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1436 B K H a g J i (ec48127_8529_1_1407 B K H a J i)

omit g in
theorem ec48127_8529_1_1533 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) (Nat.add ec48127_8529_1_434 ec48127_8529_1_166) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_803 B K) (ec48127_8529_1_192 ec48127_8529_1_408) (ec48127_8529_1_413 B K) ec48127_8529_1_434 ec48127_8529_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_803 B K) ec48127_8529_1_146 ec48127_8529_1_408 ec48127_8529_1_277 ec48127_8529_1_336 (ec48127_8529_1_806 B K ec48127_8529_1_38 ec48127_8529_1_146 (ec48127_8529_1_448 B K) (ec48127_8529_1_985 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_803 B K) ec48127_8529_1_395 ec48127_8529_1_303 (nat_lit 20) (ec48127_8529_1_806 B K ec48127_8529_1_65 ec48127_8529_1_395 (ec48127_8529_1_562 B K) (ec48127_8529_1_804 B K)))) (ec48127_8529_1_807 B K (nat_lit 1) (ec48127_8529_1_413 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88)) (ec48127_8529_1_1018 B K)) (ec48127_8529_1_1531 B K H g)

omit g in
theorem ec48127_8529_1_1535 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_991 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_971 ec48127_8529_1_991) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_971 ec48127_8529_1_991 Bool.false Bool.false (ec48127_8529_1_1532 B K H a g J i)

omit g in
theorem ec48127_8529_1_1538 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) (Nat.add ec48127_8529_1_370 ec48127_8529_1_509) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_808 B K ec48127_8529_1_370 ec48127_8529_1_509 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_803 B K) ec48127_8529_1_342 Bool.false (nat_lit 19) (ec48127_8529_1_811 B K ec48127_8529_1_395 (nat_lit 0) ec48127_8529_1_294 (ec48127_8529_1_809 B K) (ec48127_8529_1_807 B K ec48127_8529_1_65 ec48127_8529_1_395 (ec48127_8529_1_562 B K) (ec48127_8529_1_804 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503 (Nat.add ec48127_8529_1_288 ec48127_8529_1_393) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_395 (nat_lit 0) (ec48127_8529_1_98 ec48127_8529_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48127_8529_1_583) (ec48127_8529_1_586 ec48127_8529_1_23 ec48127_8529_1_395 ec48127_8529_1_217 ec48127_8529_1_581) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_583 ec48127_8529_1_288 ec48127_8529_1_393 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_583 ec48127_8529_1_189 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_8529_1_583 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48127_8529_1_583) (ec48127_8529_1_585 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec48127_8529_1_896) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_583 ec48127_8529_1_147 ec48127_8529_1_402 ec48127_8529_1_168 ec48127_8529_1_243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_583 ec48127_8529_1_91 ec48127_8529_1_101 (nat_lit 69) (ec48127_8529_1_586 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec48127_8529_1_896)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_583 ec48127_8529_1_395 ec48127_8529_1_177 (nat_lit 100) (ec48127_8529_1_585 ec48127_8529_1_23 ec48127_8529_1_395 ec48127_8529_1_217 ec48127_8529_1_581)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))))) (ec48127_8529_1_1533 B K H g)

omit g in
theorem ec48127_8529_1_1539 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_803 B K) (Nat.add ec48127_8529_1_296 ec48127_8529_1_675) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_8529_1_808 B K ec48127_8529_1_296 ec48127_8529_1_675 Bool.false Bool.true (ec48127_8529_1_811 B K ec48127_8529_1_146 (nat_lit 0) ec48127_8529_1_261 (ec48127_8529_1_809 B K) (ec48127_8529_1_807 B K ec48127_8529_1_38 ec48127_8529_1_146 (ec48127_8529_1_448 B K) (ec48127_8529_1_985 B K)) ec48127_8529_1_286) (ec48127_8529_1_1538 B K H g)

omit g in
theorem ec48127_8529_1_1540 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_413 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) (Nat.add ec48127_8529_1_296 ec48127_8529_1_675) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_413 B K) (nat_lit 0) (ec48127_8529_1_138 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_8529_1_803 B K)) (ec48127_8529_1_806 B K (nat_lit 1) (ec48127_8529_1_413 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88)) (ec48127_8529_1_1018 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1539 B K H g)

omit g in
theorem ec48127_8529_1_1541 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_413 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_413 B K) (ec48127_8529_1_1540 B K H g)

omit g in
theorem ec48127_8529_1_1542 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_369 B K H a i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec48127_8529_1_369 B K H a i) (ec48127_8529_1_398 B K) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.degree_code' B K H a g i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec48127_8529_1_331 B K H a i)).1 (ec48127_8529_1_1541 B K H g)

omit g in
theorem ec48127_8529_1_1545 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_780 ec48127_8529_1_649) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1206 B K H a J i (ec48127_8529_1_1542 B K H a g i)

omit g in
theorem ec48127_8529_1_1546 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_898) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_898 Bool.false (nat_lit 1638399) (ec48127_8529_1_1545 B K H a g J i)

omit g in
theorem ec48127_8529_1_1547 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_564 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_904 ec48127_8529_1_564) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_904 ec48127_8529_1_564 Bool.false Bool.true (ec48127_8529_1_1546 B K H a g J i)

omit g in
theorem ec48127_8529_1_1548 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_930 ec48127_8529_1_929) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1477 B K H a g J i (ec48127_8529_1_1475 B K H a g J i)

omit g in
theorem ec48127_8529_1_1549 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_939 ec48127_8529_1_922) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1472 B K H a J hJ i (ec48127_8529_1_1500 B K H a g J i)

omit g in
theorem ec48127_8529_1_1553 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_1038 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_1012 ec48127_8529_1_1038) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_1012 ec48127_8529_1_1038 Bool.true Bool.true (ec48127_8529_1_1549 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1554 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_971 ec48127_8529_1_991) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1535 B K H a g J i (ec48127_8529_1_1449 B K H a J i)

omit g in
theorem ec48127_8529_1_1555 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_904 ec48127_8529_1_564) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1547 B K H a g J i (ec48127_8529_1_1333 B K H a J i)

omit g in
theorem ec48127_8529_1_1556 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_968 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_952 ec48127_8529_1_968) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_952 ec48127_8529_1_968 Bool.true Bool.true (ec48127_8529_1_1555 B K H a g J i)

omit g in
theorem ec48127_8529_1_1559 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_909 ec48127_8529_1_913) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1522 B K H a J i (ec48127_8529_1_1507 B K H a g J i)

omit g in
theorem ec48127_8529_1_1561 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_1043 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_998 ec48127_8529_1_1043) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_998 ec48127_8529_1_1043 Bool.true Bool.false (ec48127_8529_1_1559 B K H a g J i)

omit g in
theorem ec48127_8529_1_1562 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1010 ec48127_8529_1_1014) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1495 B K H a J hJ i (ec48127_8529_1_1548 B K H a g J i)

omit g in
theorem ec48127_8529_1_1563 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_1114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1057 ec48127_8529_1_1114) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_1057 ec48127_8529_1_1114 Bool.true Bool.false (ec48127_8529_1_1562 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1564 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_952 ec48127_8529_1_968) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1556 B K H a g J i (ec48127_8529_1_1534 B K H a g J i)

omit g in
theorem ec48127_8529_1_1565 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_1034 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1027 ec48127_8529_1_1034) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_1027 ec48127_8529_1_1034 Bool.true Bool.false (ec48127_8529_1_1564 B K H a g J i)

omit g in
theorem ec48127_8529_1_1566 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_1007 ec48127_8529_1_1040) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1558 B K H a J hJ i (ec48127_8529_1_1554 B K H a g J i)

omit g in
theorem ec48127_8529_1_1567 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_998 ec48127_8529_1_1043) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1561 B K H a g J i (ec48127_8529_1_1551 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1568 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_1115 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_1108 ec48127_8529_1_1115 Bool.true Bool.true (ec48127_8529_1_1566 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1569 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_1116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_1107 ec48127_8529_1_1116) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_1107 ec48127_8529_1_1116 Bool.true Bool.true (ec48127_8529_1_1567 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1570 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1027 ec48127_8529_1_1034) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1565 B K H a g J i (ec48127_8529_1_1560 B K H a g J i)

omit g in
theorem ec48127_8529_1_1571 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_1117 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1113 ec48127_8529_1_1117) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_1113 ec48127_8529_1_1117 Bool.true Bool.true (ec48127_8529_1_1570 B K H a g J i)

omit g in
theorem ec48127_8529_1_1589 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) → False :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) (Nat.add ec48127_8529_1_1113 ec48127_8529_1_1117) (ec48127_8529_1_1571 B K H a g J i (ec48127_8529_1_1563 B K H a g J hJ i (ec48127_8529_1_1544 B K H a g J hJ i (ec48127_8529_1_1580 B K H a J i ec48127_8529_1_937 ec48127_8529_1_1026 Bool.false Bool.false (ec48127_8529_1_1583 B K H a J i ec48127_8529_1_934 Bool.false (nat_lit 1638399) (ec48127_8529_1_1454 B K H a J i (ec48127_8529_1_1588 B K H a g J i h))) (ec48127_8529_1_1580 B K H a J i ec48127_8529_1_965 ec48127_8529_1_961 Bool.false Bool.false (ec48127_8529_1_1583 B K H a J i ec48127_8529_1_957 Bool.false (nat_lit 1638399) (ec48127_8529_1_1378 B K H a J i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48127_8529_1_405 B K H a i) (ec48127_8529_1_445 K J)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) (Nat.add ec48127_8529_1_1107 ec48127_8529_1_1116) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_1576 B K H a J i) (nat_lit 0) (ec48127_8529_1_498 ec48127_8529_1_474) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_8529_1_1078 B K H a J i)) (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_474 (ec48127_8529_1_1576 B K H a J i) (ec48127_8529_1_1054 B K H a J i) (ec48127_8529_1_1080 B K H a J i)) (nat_lit 53687091199) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_1569 B K H a g J hJ i (ec48127_8529_1_1575 B K H a J i ec48127_8529_1_1058 ec48127_8529_1_1112 Bool.true Bool.true (ec48127_8529_1_1575 B K H a J i ec48127_8529_1_999 ec48127_8529_1_1022 Bool.true Bool.true (ec48127_8529_1_1575 B K H a J i ec48127_8529_1_870 ec48127_8529_1_948 Bool.true Bool.false (ec48127_8529_1_1577 B K H a J i ec48127_8529_1_860 Bool.true (nat_lit 53687091199) (ec48127_8529_1_1399 B K H a J i (ec48127_8529_1_1585 B K H a J i h))) (ec48127_8529_1_1577 B K H a J i ec48127_8529_1_945 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1448 B K H a J i (ec48127_8529_1_1587 B K H a J i h)))) (ec48127_8529_1_1536 B K H a g J hJ i)) (ec48127_8529_1_1552 B K H a g J hJ i (ec48127_8529_1_1424 B K H a g J i (ec48127_8529_1_1497 B K H a g J hJ i (ec48127_8529_1_1577 B K H a J i ec48127_8529_1_932 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1460 B K H a J i (ec48127_8529_1_1588 B K H a g J i h)))))))))))) (ec48127_8529_1_1583 B K H a J i ec48127_8529_1_955 Bool.false (nat_lit 1638399) (ec48127_8529_1_1397 B K H a J i (ec48127_8529_1_83 (ec48127_8529_1_207 K J) (ec48127_8529_1_1576 B K H a J i) (ec48127_8529_1_384 K J hJ) (ec48127_8529_1_1339 B K H a J i (ec48127_8529_1_1568 B K H a g J hJ i (ec48127_8529_1_1579 B K H a J i ec48127_8529_1_1059 ec48127_8529_1_1111 Bool.true Bool.true (ec48127_8529_1_1579 B K H a J i ec48127_8529_1_997 ec48127_8529_1_1021 Bool.true Bool.true (ec48127_8529_1_1579 B K H a J i ec48127_8529_1_871 ec48127_8529_1_947 Bool.true Bool.false (ec48127_8529_1_1581 B K H a J i ec48127_8529_1_859 Bool.true (nat_lit 53687091199) (ec48127_8529_1_1398 B K H a J i (ec48127_8529_1_1585 B K H a J i h))) (ec48127_8529_1_1581 B K H a J i ec48127_8529_1_946 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1447 B K H a J i (ec48127_8529_1_1587 B K H a J i h)))) (ec48127_8529_1_1537 B K H a g J hJ i)) (ec48127_8529_1_1553 B K H a g J hJ i (ec48127_8529_1_1425 B K H a g J i (ec48127_8529_1_1496 B K H a g J hJ i (ec48127_8529_1_1581 B K H a J i ec48127_8529_1_935 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1461 B K H a J i (ec48127_8529_1_1588 B K H a g J i h))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_8529_1_1590 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J)) (ec48127_8529_1_1589 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1591 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_8529_1_113 (ec48127_8529_1_554 B K H a i) (ec48127_8529_1_707 B K H a J i)) (ec48127_8529_1_229 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @ec48127_8529_1_2 (ec48127_8529_1_113 (ec48127_8529_1_554 B K H a i) (ec48127_8529_1_707 B K H a J i)) (ec48127_8529_1_840 B K H a J i) (ec48127_8529_1_229 K J) (@mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder (ec48127_8529_1_707 B K H a J i) (ec48127_8529_1_554 B K H a i) (ec48127_8529_1_398 B K) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.norm_code B K H a g i) (@ec48127_8529_1_264 (ec48127_8529_1_707 B K H a J i) (@pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder (ec48127_8529_1_430 K J) (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (Real.exp_pos (ec48127_8529_1_426 K J)) (ec48127_8529_1_390 B K H a i)))) (ec48127_8529_1_1590 B K H a g J hJ i)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma size_decode {x : a.Axis → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (i) :
    ‖a.decode x i‖ ≤ exp (exp K * J) := by
  exact (@ec48127_8529_1_2 (@Norm.norm Int (@SeminormedRing.toNorm Int (@SeminormedCommRing.toSeminormedRing Int ec48127_8529_1_24)) (@DFunLike.coe (@RingHom (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) Int (ec48127_8529_1_466 B K H a) ec48127_8529_1_227) (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) (fun (x : @MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) ↦ Int) (@RingHom.instFunLike (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) Int (ec48127_8529_1_466 B K H a) ec48127_8529_1_227) (@MvPolynomial.eval Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ec48127_8529_1_108 x) (ec48127_8529_1_90 B K H a i))) (ec48127_8529_1_113 (@Norm.norm (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) (@SeminormedRing.toNorm (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) (@SeminormedCommRing.toSeminormedRing (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_108) (@OAI.NumberTheory.Transcendence.MvPolynomialNorm.instSeminormedCommRingMvPolynomial_solutions (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_24))) (ec48127_8529_1_90 B K H a i)) (ec48127_8529_1_707 B K H a J i)) (ec48127_8529_1_229 K J) (@MvPolynomial.norm_eval_le_pow (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int ec48127_8529_1_24 (ec48127_8529_1_430 K J) x (@Real.one_le_exp (ec48127_8529_1_426 K J) (@mul_nonneg Real (@instMulZeroClassOfSemiring Real Real.semiring) (ec48127_8529_1_372 K) J ec48127_8529_1_20 (@IsOrderedRing.toPosMulMono Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@Even.pow_nonneg Real ec48127_8529_1_31 Real.linearOrder (@IsStrictOrderedRing.toIsOrderedRing Real ec48127_8529_1_31 ec48127_8529_1_196 Real.instIsStrictOrderedRing) (@AddGroup.existsAddOfLE Real (@AddGroupWithOne.toAddGroup Real ec48127_8529_1_40) (@Preorder.toLE Real (@PartialOrder.toPreorder Real ec48127_8529_1_196))) (@HMul.hMul Nat Nat Nat (@instHMul Nat (@Distrib.toMul Nat (@instDistribOfSemiring Nat Nat.instSemiring))) (ec48127_8529_1_7 (@instOfNatAtLeastTwo Nat (nat_lit 2) (@AddMonoidWithOne.toNatCast Nat (@AddCommMonoidWithOne.toAddMonoidWithOne Nat (@NonAssocSemiring.toAddCommMonoidWithOne Nat (@Semiring.toNonAssocSemiring Nat Nat.instSemiring)))) ec48127_8529_1_281)) (nat_lit 1)) (@even_two_mul Nat Nat.instSemiring (nat_lit 1)) K) (@ec48127_8529_1_264 J (@lt_of_lt_of_le Real ec48127_8529_1_20 ec48127_8529_1_96 ec48127_8529_1_91 J (@Mathlib.Meta.Positivity.pos_of_isNat Real ec48127_8529_1_91 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@Mathlib.Meta.NormNum.isNat_ofNat Real ec48127_8529_1_69 ec48127_8529_1_91 (nat_lit 1) (@Nat.cast_one Real ec48127_8529_1_69)) (@Eq.refl Bool (Nat.ble ec48127_8529_1_73 (nat_lit 1)))) hJ)))) hx (ec48127_8529_1_90 B K H a i)) (ec48127_8529_1_1591 B K H a g J hJ i))

omit g in
@[reducible] noncomputable def ec48127_9062_1_405 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_19

omit g in
@[reducible] noncomputable def ec48127_9062_1_408 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_9062_1_387

omit g in
@[reducible] noncomputable def ec48127_9062_1_411 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_19

omit g in
@[reducible] noncomputable def ec48127_9062_1_435 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_48

omit g in
@[reducible] noncomputable def ec48127_9062_1_460 :
    Nat :=
  Nat.mul (nat_lit 8) ec48127_9062_1_435

omit g in
@[reducible] noncomputable def ec48127_9062_1_485 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_207

omit g in
@[reducible] noncomputable def ec48127_9062_1_489 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_207

omit g in
@[reducible] noncomputable def ec48127_9062_1_500 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_248

omit g in
@[reducible] noncomputable def ec48127_9062_1_513 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_298

omit g in
@[reducible] noncomputable def ec48127_9062_1_519 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_298

omit g in
@[reducible] noncomputable def ec48127_9062_1_532 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_319

omit g in
@[reducible] noncomputable def ec48127_9062_1_535 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_319

omit g in
@[reducible] noncomputable def ec48127_9062_1_541 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_346

omit g in
@[reducible] noncomputable def ec48127_9062_1_542 :
    Nat :=
  ec48127_9062_1_380 ec48127_9062_1_346

omit g in
@[reducible] noncomputable def ec48127_9062_1_549 :
    Nat :=
  Nat.mul (nat_lit 2) ec48127_9062_1_541

omit g in
@[reducible] noncomputable def ec48127_9062_1_552 :
    Nat :=
  ec48127_9062_1_379 ec48127_9062_1_360

omit g in
@[reducible] noncomputable def ec48127_9062_1_553 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_9062_1_542

omit g in
@[reducible] noncomputable def ec48127_9062_1_645 :
    Nat :=
  Nat.add ec48127_9062_1_505 ec48127_9062_1_408

omit g in
@[reducible] noncomputable def ec48127_9062_1_650 :
    Nat :=
  Nat.add ec48127_9062_1_513 ec48127_9062_1_411

omit g in
@[reducible] noncomputable def ec48127_9062_1_652 :
    Nat :=
  Nat.add ec48127_9062_1_532 ec48127_9062_1_405

omit g in
@[reducible] noncomputable def ec48127_9062_1_678 :
    Nat :=
  Nat.add ec48127_9062_1_500 ec48127_9062_1_535

omit g in
@[reducible] noncomputable def ec48127_9062_1_682 :
    Nat :=
  ec48127_9062_1_1 ec48127_9062_1_678

omit g in
@[reducible] noncomputable def ec48127_9062_1_686 :
    Nat :=
  Nat.add ec48127_9062_1_519 ec48127_9062_1_549

omit g in
@[reducible] noncomputable def ec48127_9062_1_690 :
    Nat :=
  ec48127_9062_1_1 ec48127_9062_1_686

omit g in
@[reducible] noncomputable def ec48127_9062_1_722 :
    Nat :=
  Nat.add ec48127_9062_1_489 ec48127_9062_1_650

omit g in
@[reducible] noncomputable def ec48127_9062_1_727 :
    Nat :=
  ec48127_9062_1_1 ec48127_9062_1_722

omit g in
@[reducible] noncomputable def ec48127_9062_1_745 :
    Nat :=
  Nat.add ec48127_9062_1_553 ec48127_9062_1_645

omit g in
@[reducible] noncomputable def ec48127_9062_1_747 :
    Nat :=
  ec48127_9062_1_24 ec48127_9062_1_745

omit g in
@[reducible] noncomputable def ec48127_9062_1_753 :
    Nat :=
  Nat.add ec48127_9062_1_652 ec48127_9062_1_552

omit g in
@[reducible] noncomputable def ec48127_9062_1_758 :
    Nat :=
  ec48127_9062_1_1 ec48127_9062_1_753

omit g in
@[reducible] noncomputable def ec48127_9062_1_783 :
    Nat :=
  Nat.add ec48127_9062_1_682 ec48127_9062_1_690

omit g in
@[reducible] noncomputable def ec48127_9062_1_817 :
    Nat :=
  Nat.add ec48127_9062_1_747 ec48127_9062_1_727

omit g in
@[reducible] noncomputable def ec48127_9062_1_834 :
    Nat :=
  Nat.add ec48127_9062_1_715 ec48127_9062_1_796

omit g in
@[reducible] noncomputable def ec48127_9062_1_859 :
    Nat :=
  Nat.add ec48127_9062_1_758 ec48127_9062_1_817

omit g in
@[reducible] noncomputable def ec48127_9062_1_884 :
    Nat :=
  Nat.add ec48127_9062_1_783 ec48127_9062_1_859

omit g in
theorem ec48127_9062_1_941 :
    ∀ (K J : Real), @LT.lt.{0} Real Real.instLT (ec48127_9062_1_236 K J) (ec48127_9062_1_189 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_635 ec48127_9062_1_539) Bool.true :=
  fun (K J : Real) ↦ ec48127_9062_1_879 K J (ec48127_9062_1_236 K J) (ec48127_9062_1_189 K J) ec48127_9062_1_635 ec48127_9062_1_539 (ec48127_9062_1_880 K J (ec48127_9062_1_177 K J) ec48127_9062_1_614 (nat_lit 256) (ec48127_9062_1_871 K J ec48127_9062_1_404 (ec48127_9062_1_177 K J) (ec48127_9062_1_867 K J) (ec48127_9062_1_873 K J))) (ec48127_9062_1_933 K J)

omit g in
theorem ec48127_9062_1_958 :
    ∀ (B K J : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 32767000058982200) ec48127_9062_1_369 (Nat.add (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) (Nat.mul (Nat.succ n) (Nat.add (ec48127_9062_1_380 ec48127_9062_1_360) (Nat.add ec48127_9062_1_485 ec48127_9062_1_460))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_579 K J) (ec48127_9062_1_238 K J) :=
  fun (B K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J) (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) (ec48127_9062_1_579 K J) (ec48127_9062_1_238 K J) (Nat.add ec48127_9062_1_485 ec48127_9062_1_460) (ec48127_9062_1_380 ec48127_9062_1_360) (ec48127_9062_1_843 B K J (ec48127_9062_1_425 K J) ec48127_9062_1_372 ec48127_9062_1_485 ec48127_9062_1_460 (ec48127_9062_1_838 B K J ec48127_9062_1_207 (ec48127_9062_1_425 K J) (ec48127_9062_1_725 B J) (ec48127_9062_1_920 B K J)) (ec48127_9062_1_848 B K J ec48127_9062_1_359 ec48127_9062_1_435 (nat_lit 8) (ec48127_9062_1_838 B K J ec48127_9062_1_48 ec48127_9062_1_359 (ec48127_9062_1_345 J) (ec48127_9062_1_924 B K J)))) (ec48127_9062_1_839 B K J ec48127_9062_1_360 (ec48127_9062_1_238 K J) (ec48127_9062_1_826 B K J) (ec48127_9062_1_836 B K J))

omit g in
theorem ec48127_9062_1_959 :
    ∀ (B K J : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 32767000058982200) ec48127_9062_1_369 (Nat.add (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) (Nat.mul (Nat.succ (nat_lit 819199)) (Nat.add (ec48127_9062_1_380 ec48127_9062_1_360) (Nat.add ec48127_9062_1_485 ec48127_9062_1_460))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_579 K J) (ec48127_9062_1_238 K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_958 B K J (nat_lit 819199)

omit g in
theorem ec48127_9062_1_960 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32767000058982200) ec48127_9062_1_369 (ec48127_9062_1_832 B K J)) (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) Bool.true → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_579 K J) (ec48127_9062_1_238 K J) :=
  fun (B K J : Real) ↦ ec48127_9062_1_959 B K J (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_9062_1_961 :
    ∀ (B K J : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_9062_1_0 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_9062_1_121) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_553 ec48127_9062_1_645) Bool.true :=
  fun (B K J : Real) ↦ ec48127_9062_1_847 B K J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_9062_1_0 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_9062_1_121) ec48127_9062_1_553 ec48127_9062_1_645 (ec48127_9062_1_841 B K J (ec48127_9062_1_0 K) ec48127_9062_1_542 (nat_lit 65536) (ec48127_9062_1_839 B K J ec48127_9062_1_346 (ec48127_9062_1_0 K) (ec48127_9062_1_816 B K J) (ec48127_9062_1_898 B K J))) (ec48127_9062_1_843 B K J K ec48127_9062_1_121 ec48127_9062_1_505 ec48127_9062_1_408 (ec48127_9062_1_919 B K J) (ec48127_9062_1_858 B K J (nat_lit 1048576) (ec48127_9062_1_929 B K J)))

omit g in
theorem ec48127_9062_1_965 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_682 ec48127_9062_1_690) (Bool.or Bool.false Bool.false) :=
  fun (B K J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_682 ec48127_9062_1_690 Bool.false Bool.false (ec48127_9062_1_849 B K J ec48127_9062_1_678 Bool.false (nat_lit 819199) (ec48127_9062_1_845 B K J K (ec48127_9062_1_39 K) ec48127_9062_1_500 ec48127_9062_1_535 (ec48127_9062_1_839 B K J ec48127_9062_1_248 K (ec48127_9062_1_768 B K J) (ec48127_9062_1_916 B K J)) (ec48127_9062_1_838 B K J ec48127_9062_1_319 (ec48127_9062_1_39 K) (ec48127_9062_1_789 B K J) (ec48127_9062_1_903 B K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2)) (ec48127_9062_1_849 B K J ec48127_9062_1_686 Bool.false (nat_lit 819199) (ec48127_9062_1_844 B K J (ec48127_9062_1_354 K) (ec48127_9062_1_52 K) ec48127_9062_1_519 ec48127_9062_1_549 (ec48127_9062_1_839 B K J ec48127_9062_1_298 (ec48127_9062_1_354 K) (ec48127_9062_1_779 B K J) (ec48127_9062_1_912 B K J)) (ec48127_9062_1_848 B K J (ec48127_9062_1_0 K) ec48127_9062_1_541 (nat_lit 2) (ec48127_9062_1_838 B K J ec48127_9062_1_346 (ec48127_9062_1_0 K) (ec48127_9062_1_816 B K J) (ec48127_9062_1_898 B K J))) (ec48127_9062_1_244 K)))

omit g in
theorem ec48127_9062_1_1009 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → (∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → (∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_350 B K H a v ec48127_9062_1_45 (ec48127_9062_1_787 B K H a x z))) (ec48127_9062_1_556 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (hx : ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (hz : ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ @Option.casesOn.{0, 0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) (fun (x_1 : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_350 B K H a x_1 ec48127_9062_1_45 (ec48127_9062_1_787 B K H a x z))) (ec48127_9062_1_556 K J)) v (@Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_820 B K H a x z)) (ec48127_9062_1_556 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347 (ec48127_9062_1_556 K J)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_820 B K H a x z)) (ec48127_9062_1_556 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347 (ec48127_9062_1_556 K J))) (@ec48127_9062_1_27 (ec48127_9062_1_820 B K H a x z) ec48127_9062_1_45 (fun (_a : Int) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 _a) (ec48127_9062_1_556 K J)) (@Option.elim_none.{1, 0} Int (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) ec48127_9062_1_45 (ec48127_9062_1_787 B K H a x z)))) (ec48127_9062_1_886 K J)) fun (val : @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) ↦ @Sigma.casesOn.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_971 B K H a i)) (fun (x_1 : @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_971 B K H a i)) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_972 B K H a (ec48127_9062_1_975 B K H a x_1) ec48127_9062_1_45 (ec48127_9062_1_978 B K H a x z))) (ec48127_9062_1_969 K J)) val fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_989 B K H a x z i j)) (ec48127_9062_1_979 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_979 K J)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 (ec48127_9062_1_989 B K H a x z i j)) (ec48127_9062_1_979 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_979 K J))) (@ec48127_9062_1_27 (ec48127_9062_1_989 B K H a x z i j) (ec48127_9062_1_994 B K H a x z i j) (fun (_a : Int) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_296 _a) (ec48127_9062_1_979 K J)) (@Option.elim_some.{1, 0} Int (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_980 B K H a i)) ec48127_9062_1_45 (ec48127_9062_1_982 B K H a x z) (ec48127_9062_1_981 B K H a i j)))) (@Decidable.casesOn.{0} (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51) (fun (x_1 : Decidable (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51)) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_979 K J)) (ec48127_9062_1_991 B K H a i j) (fun (h : Not (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51)) ↦ @ec48127_9062_1_999 B K H a x z J i j (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347 (ec48127_9062_1_1000 K J)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_1000 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347 (ec48127_9062_1_1000 K J))) (@ec48127_9062_1_998 B K H a x z i j (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec48127_9062_1_347) (@ec48127_9062_1_997 B K H a x z i j ec48127_9062_1_347 (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder)) (@ec48127_9062_1_996 B K H a x z i j ec48127_9062_1_45 ec48127_9062_1_296 (@if_neg.{1} (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51) (ec48127_9062_1_991 B K H a i j) h Int (ec48127_9062_1_992 B K H a x z i j) ec48127_9062_1_45))) (ec48127_9062_1_1000 K J))) (ec48127_9062_1_886 K J)) fun (h : @Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51) ↦ @ec48127_9062_1_999 B K H a x z J i j (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_1007 B K H a x z i j) (ec48127_9062_1_1001 K J)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_1001 K J)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_1007 B K H a x z i j) (ec48127_9062_1_1001 K J))) (@ec48127_9062_1_998 B K H a x z i j (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_1007 B K H a x z i j)) (@ec48127_9062_1_997 B K H a x z i j (ec48127_9062_1_1007 B K H a x z i j) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder)) (@ec48127_9062_1_996 B K H a x z i j (ec48127_9062_1_1008 B K H a x z i j) ec48127_9062_1_296 (@if_pos.{1} (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51) (ec48127_9062_1_991 B K H a i j) h Int (ec48127_9062_1_1008 B K H a x z i j) ec48127_9062_1_45))) (ec48127_9062_1_1001 K J))) (@ec48127_9062_1_2 (ec48127_9062_1_296 (ec48127_9062_1_38 (@instHSub.{0} Int (@SubNegMonoid.toSub.{0} Int ec48127_9062_1_289)) (ec48127_9062_1_1003 B K H a z i j) (ec48127_9062_1_1004 B K H a x i j))) (ec48127_9062_1_97 (ec48127_9062_1_1005 B K H a z i j) (ec48127_9062_1_1006 B K H a x i j)) (ec48127_9062_1_1001 K J) (@norm_sub_le.{0} Int ec48127_9062_1_220 (ec48127_9062_1_1003 B K H a z i j) (ec48127_9062_1_1004 B K H a x i j)) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec48127_9062_1_46 ec48127_9062_1_54 (ec48127_9062_1_1005 B K H a z i j) (ec48127_9062_1_413 K J) (ec48127_9062_1_1006 B K H a x i j) (ec48127_9062_1_203 K J) (hz (ec48127_9062_1_1002 B K H a i j)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size_decode B K H a g x J hJ hx (ec48127_9062_1_1002 B K H a i j)))))

omit g in
theorem ec48127_9062_1_1011 :
    ∀ (B K J : Real), @Eq.{1} Real (ec48127_9062_1_425 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_354 K) (ec48127_9062_1_34 J)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_489 ec48127_9062_1_650) Bool.false :=
  fun (B K J : Real) ↦ ec48127_9062_1_844 B K J (ec48127_9062_1_425 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_354 K) (ec48127_9062_1_34 J)) ec48127_9062_1_489 ec48127_9062_1_650 (ec48127_9062_1_839 B K J ec48127_9062_1_207 (ec48127_9062_1_425 K J) (ec48127_9062_1_725 B J) (ec48127_9062_1_920 B K J)) (ec48127_9062_1_843 B K J (ec48127_9062_1_354 K) (ec48127_9062_1_34 J) ec48127_9062_1_513 ec48127_9062_1_411 (ec48127_9062_1_838 B K J ec48127_9062_1_298 (ec48127_9062_1_354 K) (ec48127_9062_1_779 B K J) (ec48127_9062_1_912 B K J)) (ec48127_9062_1_838 B K J ec48127_9062_1_19 (ec48127_9062_1_34 J) ec48127_9062_1_201 (ec48127_9062_1_926 B K J)))

omit g in
theorem ec48127_9062_1_1015 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → (∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → (∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_9062_1_316 B K H a x v) (ec48127_9062_1_819 B K H a x z v)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_9062_1_413 K J) (ec48127_9062_1_556 K J)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (hx : ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (hz : ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ @add_le_add.{0} Real Real.instAdd Real.instPreorder ec48127_9062_1_46 ec48127_9062_1_54 (ec48127_9062_1_316 B K H a x v) (ec48127_9062_1_413 K J) (ec48127_9062_1_819 B K H a x z v) (ec48127_9062_1_556 K J) (hx v) (ec48127_9062_1_1009 B K H a g x z J hJ hx hz v)

omit g in
theorem ec48127_9062_1_1020 :
    ∀ (B K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) ec48127_9062_1_859 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_783 ec48127_9062_1_859) (Bool.or Bool.false Bool.true) :=
  fun (B K J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_783 ec48127_9062_1_859 Bool.false Bool.true (ec48127_9062_1_965 B K J)

omit g in
theorem ec48127_9062_1_1022 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → (∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → (∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_679 K J) (ec48127_9062_1_330 K J) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_829 B K H a x z v) (ec48127_9062_1_330 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (hx : ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (hz : ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ @le_trans.{0} Real Real.instPreorder (ec48127_9062_1_829 B K H a x z v) (ec48127_9062_1_679 K J) (ec48127_9062_1_330 K J) (ec48127_9062_1_1015 B K H a g x z J hJ hx hz v)

omit g in
theorem ec48127_9062_1_1030 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_553 ec48127_9062_1_645) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_961 B K J ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false K).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (ec48127_9062_1_908 B K H g)))

omit g in
theorem ec48127_9062_1_1034 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.mul (Nat.succ (nat_lit 24)) ec48127_9062_1_745) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_849 B K J ec48127_9062_1_745 Bool.true (nat_lit 24) (ec48127_9062_1_1030 B K H g J)

omit g in
theorem ec48127_9062_1_1036 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_489 ec48127_9062_1_650) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1011 B K J ((ec48127_9062_1_377 K J).2.2.2.2.2.2.1 ((ec48127_9062_1_365 K J).1 (ec48127_9062_1_909 B K H g) (ec48127_9062_1_204 J hJ)))

omit g in
theorem ec48127_9062_1_1038 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) ec48127_9062_1_727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_747 ec48127_9062_1_727) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_747 ec48127_9062_1_727 Bool.true Bool.false (ec48127_9062_1_1034 B K H g J)

omit g in
theorem ec48127_9062_1_1039 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_9062_1_722) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_849 B K J ec48127_9062_1_722 Bool.false (nat_lit 819199) (ec48127_9062_1_1036 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1086 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_747 ec48127_9062_1_727) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1038 B K H g J (ec48127_9062_1_1039 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1099 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_758 ec48127_9062_1_817) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_758 ec48127_9062_1_817 Bool.false Bool.true (ec48127_9062_1_849 B K J ec48127_9062_1_753 Bool.false (nat_lit 819199) (ec48127_9062_1_845 B K J (ec48127_9062_1_127 K J) (ec48127_9062_1_238 K J) ec48127_9062_1_652 ec48127_9062_1_552 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_9062_1_840 B K J) (ec48127_9062_1_39 K) (ec48127_9062_1_34 J) ec48127_9062_1_532 ec48127_9062_1_405 (ec48127_9062_1_839 B K J ec48127_9062_1_319 (ec48127_9062_1_39 K) (ec48127_9062_1_789 B K J) (ec48127_9062_1_903 B K J)) (ec48127_9062_1_839 B K J ec48127_9062_1_19 (ec48127_9062_1_34 J) ec48127_9062_1_201 (ec48127_9062_1_926 B K J))) (ec48127_9062_1_838 B K J ec48127_9062_1_360 (ec48127_9062_1_238 K J) (ec48127_9062_1_826 B K J) (ec48127_9062_1_836 B K J)) (ec48127_9062_1_439 K J hJ))) (ec48127_9062_1_1086 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1100 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_386 ec48127_9062_1_451) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_811 K J ec48127_9062_1_112 (ec48127_9062_1_328 K) ec48127_9062_1_386 ec48127_9062_1_451 (ec48127_9062_1_810 K J ec48127_9062_1_78 ec48127_9062_1_378 (nat_lit 18446744073709551616) (ec48127_9062_1_800 K J ec48127_9062_1_35 ec48127_9062_1_78 (ec48127_9062_1_181 K) (ec48127_9062_1_914 K J))) (ec48127_9062_1_799 K J ec48127_9062_1_188 (ec48127_9062_1_328 K) (ec48127_9062_1_665 K J) (ec48127_9062_1_902 K J)) (ec48127_9062_1_1097 B K H g)

omit g in
theorem ec48127_9062_1_1101 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.mul (Nat.succ (nat_lit 419423999)) ec48127_9062_1_612) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_807 K J ec48127_9062_1_612 Bool.true (nat_lit 419423999) (ec48127_9062_1_1100 B K H g J)

omit g in
theorem ec48127_9062_1_1102 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) ec48127_9062_1_649 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_638 ec48127_9062_1_649) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_808 K J ec48127_9062_1_638 ec48127_9062_1_649 Bool.true Bool.true (ec48127_9062_1_1101 B K H g J)

omit g in
theorem ec48127_9062_1_1104 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) ec48127_9062_1_884 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) ↦ ec48127_9062_1_846 B K J ec48127_9062_1_834 ec48127_9062_1_884 Bool.true Bool.true (ec48127_9062_1_1103 B K H g J)

omit g in
theorem ec48127_9062_1_1107 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_783 ec48127_9062_1_859) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1020 B K J (ec48127_9062_1_1099 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1113 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_840 B K J) (Nat.add ec48127_9062_1_834 ec48127_9062_1_884) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1104 B K H g J (ec48127_9062_1_1107 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1116 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_579 K J) (ec48127_9062_1_238 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_960 B K J (ec48127_9062_1_1113 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1117 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_177 K J) (ec48127_9062_1_419 K J) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_177 K J) (ec48127_9062_1_419 K J)) (ec48127_9062_1_238 K J) (ec48127_9062_1_579 K J) (ec48127_9062_1_83 (ec48127_9062_1_177 K J) (ec48127_9062_1_399 K J) (ec48127_9062_1_336 K J hJ)) (ec48127_9062_1_1116 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1118 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_419 K J) (ec48127_9062_1_177 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_9062_1_177 K J) (ec48127_9062_1_419 K J) (ec48127_9062_1_1117 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1119 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp K) (ec48127_9062_1_349 K) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp K) (ec48127_9062_1_349 K)) (ec48127_9062_1_177 K J) (ec48127_9062_1_419 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe J (Real.exp K) (ec48127_9062_1_349 K) (ec48127_9062_1_177 K J) (ec48127_9062_1_419 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48127_9062_1_117 J (Real.exp K)) (ec48127_9062_1_177 K J) (ec48127_9062_1_373 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge J (Real.exp K) (ec48127_9062_1_282 J) (ec48127_9062_1_291 K) (ec48127_9062_1_373 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single J) (ec48127_9062_1_25 K) (ec48127_9062_1_132 J (ec48127_9062_1_291 K) (ec48127_9062_1_291 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48127_9062_1_291 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (Real.exp K) J (ec48127_9062_1_291 K) (ec48127_9062_1_282 J) (ec48127_9062_1_373 K J) (ec48127_9062_1_25 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR J (ec48127_9062_1_291 K) ec48127_9062_1_78 (ec48127_9062_1_291 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48127_9062_1_291 K))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale J (nat_lit 256) (ec48127_9062_1_328 K) (ec48127_9062_1_399 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48127_9062_1_117 J (ec48127_9062_1_328 K)) (ec48127_9062_1_399 K J) (ec48127_9062_1_514 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge J (ec48127_9062_1_328 K) (ec48127_9062_1_282 J) (ec48127_9062_1_449 K) (ec48127_9062_1_514 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single J) (ec48127_9062_1_339 K) (ec48127_9062_1_132 J (ec48127_9062_1_449 K) (ec48127_9062_1_449 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48127_9062_1_449 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48127_9062_1_328 K) J (ec48127_9062_1_449 K) (ec48127_9062_1_282 J) (ec48127_9062_1_514 K J) (ec48127_9062_1_339 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single J) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR J (ec48127_9062_1_449 K) ec48127_9062_1_78 (ec48127_9062_1_449 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48127_9062_1_449 K)))))) (ec48127_9062_1_204 J hJ)) (ec48127_9062_1_1118 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1120 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_349 K) (Real.exp K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (Real.exp K) (ec48127_9062_1_349 K) (ec48127_9062_1_1119 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1121 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) (Nat.add ec48127_9062_1_287 ec48127_9062_1_324) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_749 K J) (ec48127_9062_1_419 K J) (ec48127_9062_1_177 K J) ec48127_9062_1_287 ec48127_9062_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_749 K J) (ec48127_9062_1_399 K J) ec48127_9062_1_245 (nat_lit 256) (ec48127_9062_1_752 K J ec48127_9062_1_32 (ec48127_9062_1_399 K J) (ec48127_9062_1_482 K J) (ec48127_9062_1_887 K J))) (ec48127_9062_1_754 K J ec48127_9062_1_101 (ec48127_9062_1_177 K J) (ec48127_9062_1_684 K J) (ec48127_9062_1_750 K J)) (ec48127_9062_1_1118 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1122 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) ec48127_9062_1_402 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_749 K J) (Nat.add ec48127_9062_1_473 ec48127_9062_1_402) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_757 K J ec48127_9062_1_473 ec48127_9062_1_402 Bool.true Bool.false (ec48127_9062_1_1121 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1123 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_472 ec48127_9062_1_436) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_811 K J (ec48127_9062_1_349 K) (Real.exp K) ec48127_9062_1_472 ec48127_9062_1_436 (ec48127_9062_1_810 K J (ec48127_9062_1_328 K) ec48127_9062_1_448 (nat_lit 256) (ec48127_9062_1_800 K J ec48127_9062_1_188 (ec48127_9062_1_328 K) (ec48127_9062_1_665 K J) (ec48127_9062_1_902 K J))) (ec48127_9062_1_911 K J) (ec48127_9062_1_1120 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1124 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.mul (Nat.succ (nat_lit 1638374)) ec48127_9062_1_643) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_807 K J ec48127_9062_1_643 Bool.true (nat_lit 1638374) (ec48127_9062_1_1123 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1125 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_591 ec48127_9062_1_576) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_879 K J (ec48127_9062_1_349 K) (Real.exp K) ec48127_9062_1_591 ec48127_9062_1_576 (ec48127_9062_1_880 K J (ec48127_9062_1_328 K) ec48127_9062_1_582 (nat_lit 256) (ec48127_9062_1_871 K J ec48127_9062_1_374 (ec48127_9062_1_328 K) (ec48127_9062_1_861 K J) (ec48127_9062_1_915 K J))) (ec48127_9062_1_875 K J ec48127_9062_1_366 (Real.exp K) (ec48127_9062_1_855 K J) (ec48127_9062_1_921 K J)) (ec48127_9062_1_1120 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1126 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 417791999)) ec48127_9062_1_729) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_883 K J ec48127_9062_1_729 Bool.true (nat_lit 417791999) (ec48127_9062_1_1125 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1127 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) ec48127_9062_1_728 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_743 ec48127_9062_1_728) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_878 K J ec48127_9062_1_743 ec48127_9062_1_728 Bool.true Bool.true (ec48127_9062_1_1126 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1128 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_638 ec48127_9062_1_649) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1102 B K H g J (ec48127_9062_1_1124 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1129 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_785 ec48127_9062_1_763) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1035 K J hJ (ec48127_9062_1_1128 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1130 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_803 K J) (Nat.add ec48127_9062_1_824 ec48127_9062_1_852) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1076 K J (ec48127_9062_1_1129 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1131 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_497 K J) (ec48127_9062_1_264 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 30948028745486219909726182400) ec48127_9062_1_338 (ec48127_9062_1_784 K J) (Nat.add ec48127_9062_1_824 ec48127_9062_1_852) (ec48127_9062_1_497 K J) (ec48127_9062_1_264 K J) (Nat.add ec48127_9062_1_490 ec48127_9062_1_428) (ec48127_9062_1_351 ec48127_9062_1_325) (ec48127_9062_1_805 K J (ec48127_9062_1_238 K J) ec48127_9062_1_372 ec48127_9062_1_490 ec48127_9062_1_428 (ec48127_9062_1_799 K J ec48127_9062_1_297 (ec48127_9062_1_238 K J) (ec48127_9062_1_761 K J) (ec48127_9062_1_893 K J)) (ec48127_9062_1_806 K J ec48127_9062_1_359 ec48127_9062_1_417 (nat_lit 8) (ec48127_9062_1_799 K J ec48127_9062_1_104 ec48127_9062_1_359 (ec48127_9062_1_457 K J) (ec48127_9062_1_910 K J)))) (ec48127_9062_1_800 K J ec48127_9062_1_325 (ec48127_9062_1_264 K J) (ec48127_9062_1_773 K J) (ec48127_9062_1_802 K J)) (nat_lit 1638399) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_1130 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1132 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_189 K J) (ec48127_9062_1_236 K J) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_189 K J) (ec48127_9062_1_236 K J)) (ec48127_9062_1_264 K J) (ec48127_9062_1_497 K J) (ec48127_9062_1_83 (ec48127_9062_1_189 K J) (ec48127_9062_1_177 K J) (ec48127_9062_1_361 K J hJ)) (ec48127_9062_1_1131 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1133 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_236 K J) (ec48127_9062_1_189 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_9062_1_189 K J) (ec48127_9062_1_236 K J) (ec48127_9062_1_1132 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1134 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_635 ec48127_9062_1_539) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_941 K J (ec48127_9062_1_1133 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1135 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.mul (Nat.succ (nat_lit 24)) ec48127_9062_1_721) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_883 K J ec48127_9062_1_721 Bool.true (nat_lit 24) (ec48127_9062_1_1134 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1136 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_9062_1_874 K J) (Nat.add ec48127_9062_1_743 ec48127_9062_1_728) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ ec48127_9062_1_1127 B K H g J hJ (ec48127_9062_1_1135 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1182 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → Not (@LE.le.{0} Real Real.instLE (ec48127_9062_1_679 K J) (ec48127_9062_1_241 K J)) → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_9062_1_679 K J) (ec48127_9062_1_241 K J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1036) ec48127_9062_1_144 (ec48127_9062_1_724 K J) (Nat.add ec48127_9062_1_546 ec48127_9062_1_710) (ec48127_9062_1_1176 K J ec48127_9062_1_546 ec48127_9062_1_710 Bool.false Bool.true (ec48127_9062_1_1176 K J ec48127_9062_1_331 ec48127_9062_1_383 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_9062_1_1146 K J) ec48127_9062_1_299 Bool.false (nat_lit 254) (ec48127_9062_1_1173 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1148 K J) (nat_lit 0) ec48127_9062_1_246 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_9062_1_1146 K J)) (ec48127_9062_1_1171 K J) ((ec48127_9062_1_377 K J).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules K ec48127_9062_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero J (ec48127_9062_1_204 J hJ))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_9062_1_1146 K J) (ec48127_9062_1_1161 K J) (ec48127_9062_1_1148 K J) ec48127_9062_1_231 ec48127_9062_1_246 (ec48127_9062_1_1150 K J (nat_lit 1) (ec48127_9062_1_1161 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1036)) (ec48127_9062_1_1137 K J)) (ec48127_9062_1_1171 K J) (ec48127_9062_1_1164 K J).2)) (ec48127_9062_1_1176 K J ec48127_9062_1_465 ec48127_9062_1_640 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_1146 K J) (ec48127_9062_1_1178 K J) (ec48127_9062_1_1153 K J) ec48127_9062_1_320 ec48127_9062_1_308 (ec48127_9062_1_1150 K J ec48127_9062_1_101 (ec48127_9062_1_1178 K J) (ec48127_9062_1_684 K J) (ec48127_9062_1_750 K J)) (ec48127_9062_1_1141 K J ec48127_9062_1_43 (ec48127_9062_1_1153 K J) (ec48127_9062_1_1169 K J) (ec48127_9062_1_1158 K J)) (ec48127_9062_1_233 K J)) (ec48127_9062_1_1122 B K H g J hJ (ec48127_9062_1_1173 K J (ec48127_9062_1_1153 K J) (ec48127_9062_1_1161 K J) ec48127_9062_1_284 ec48127_9062_1_227 (ec48127_9062_1_1150 K J ec48127_9062_1_43 (ec48127_9062_1_1153 K J) (ec48127_9062_1_1169 K J) (ec48127_9062_1_1158 K J)) (ec48127_9062_1_1141 K J (nat_lit 1) (ec48127_9062_1_1161 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1036)) (ec48127_9062_1_1137 K J)) (ec48127_9062_1_62 (nat_lit 0) (ec48127_9062_1_1170 K J) (ec48127_9062_1_1174 K J) (ec48127_9062_1_1139 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec48127_9062_1_106 (ec48127_9062_1_719 K J) (Nat.add ec48127_9062_1_484 ec48127_9062_1_390) (ec48127_9062_1_1170 K J) (ec48127_9062_1_1174 K J) ec48127_9062_1_165 (ec48127_9062_1_114 ec48127_9062_1_11) (ec48127_9062_1_1143 K J) (ec48127_9062_1_1159 K J ec48127_9062_1_11 (ec48127_9062_1_1174 K J) (ec48127_9062_1_1160 K J) (ec48127_9062_1_1142 K J)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_9062_1_1180 K J) ec48127_9062_1_484 ec48127_9062_1_390 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_9062_1_1180 K J) (ec48127_9062_1_1168 K J) (ec48127_9062_1_1156 K J) ec48127_9062_1_267 ec48127_9062_1_364 (ec48127_9062_1_1159 K J ec48127_9062_1_63 (ec48127_9062_1_1168 K J) (ec48127_9062_1_1140 K J) (ec48127_9062_1_1163 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_9062_1_1180 K J) (ec48127_9062_1_1174 K J) (ec48127_9062_1_1170 K J) ec48127_9062_1_228 ec48127_9062_1_165 (ec48127_9062_1_1157 K J ec48127_9062_1_11 (ec48127_9062_1_1174 K J) (ec48127_9062_1_1160 K J) (ec48127_9062_1_1142 K J)) (ec48127_9062_1_1143 K J)) (ec48127_9062_1_1154 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_1180 K J) (ec48127_9062_1_1166 K J) (ec48127_9062_1_1168 K J) ec48127_9062_1_223 ec48127_9062_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_9062_1_1180 K J) (ec48127_9062_1_1170 K J) ec48127_9062_1_164 (nat_lit 2) (ec48127_9062_1_1159 K J (nat_lit 1) (ec48127_9062_1_1170 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_9062_1_869 K J))) (ec48127_9062_1_1157 K J ec48127_9062_1_63 (ec48127_9062_1_1168 K J) (ec48127_9062_1_1140 K J) (ec48127_9062_1_1163 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_9062_1_1168 K J) (ec48127_9062_1_1166 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_9062_1_1168 K J) (ec48127_9062_1_1166 K J)) (ec48127_9062_1_564 K J) (ec48127_9062_1_499 K J) (ec48127_9062_1_62 (nat_lit 1) (ec48127_9062_1_1168 K J) (ec48127_9062_1_1170 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec48127_9062_1_102 (ec48127_9062_1_717 K J) (Nat.add ec48127_9062_1_281 ec48127_9062_1_565) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1168 K J) (nat_lit 0) (ec48127_9062_1_136 ec48127_9062_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_9062_1_1145 K J)) (ec48127_9062_1_1177 K J ec48127_9062_1_64 (ec48127_9062_1_1168 K J) (ec48127_9062_1_1152 K J) (ec48127_9062_1_1149 K J)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_9062_1_1175 K J ec48127_9062_1_281 ec48127_9062_1_565 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_9062_1_1145 K J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1174 K J) (nat_lit 0) ec48127_9062_1_229 (ec48127_9062_1_1172 K J) (ec48127_9062_1_1147 K J ec48127_9062_1_26 (ec48127_9062_1_1174 K J) (ec48127_9062_1_1162 K J) (ec48127_9062_1_1144 K J)) (ec48127_9062_1_1164 K J).1) (ec48127_9062_1_1175 K J ec48127_9062_1_225 ec48127_9062_1_491 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_9062_1_1145 K J) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1170 K J) (nat_lit 0) ec48127_9062_1_166 (ec48127_9062_1_1172 K J) (ec48127_9062_1_1147 K J (nat_lit 1) (ec48127_9062_1_1170 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec48127_9062_1_1167 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1170 K J) (ec48127_9062_1_1139 K J))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_9062_1_1145 K J) (ec48127_9062_1_1156 K J) (ec48127_9062_1_1168 K J) ec48127_9062_1_357 ec48127_9062_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_9062_1_1145 K J) (ec48127_9062_1_1174 K J) (ec48127_9062_1_1170 K J) ec48127_9062_1_217 ec48127_9062_1_163 (ec48127_9062_1_1177 K J ec48127_9062_1_26 (ec48127_9062_1_1174 K J) (ec48127_9062_1_1162 K J) (ec48127_9062_1_1144 K J)) (ec48127_9062_1_1177 K J (nat_lit 1) (ec48127_9062_1_1170 K J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec48127_9062_1_1167 K J))) (ec48127_9062_1_1147 K J ec48127_9062_1_64 (ec48127_9062_1_1168 K J) (ec48127_9062_1_1152 K J) (ec48127_9062_1_1149 K J)) (ec48127_9062_1_1154 K J)))))) (ec48127_9062_1_1081 K J (ec48127_9062_1_1115 K J hJ (ec48127_9062_1_1165 K J ec48127_9062_1_860 ec48127_9062_1_866 Bool.true Bool.true (ec48127_9062_1_1165 K J ec48127_9062_1_677 ec48127_9062_1_831 Bool.true Bool.true (ec48127_9062_1_1151 K J ec48127_9062_1_671 Bool.true (nat_lit 6399) (ec48127_9062_1_1062 K J (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec48127_9062_1_1179 K J) (ec48127_9062_1_1138 K J) (ec48127_9062_1_1181 K J h) (ec48127_9062_1_1155 K J)))) (ec48127_9062_1_1106 K J hJ)) (ec48127_9062_1_1165 K J ec48127_9062_1_798 ec48127_9062_1_815 Bool.true Bool.true (ec48127_9062_1_1111 B K H g J (ec48127_9062_1_1151 K J ec48127_9062_1_744 Bool.true (nat_lit 6399) (ec48127_9062_1_1094 K J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec48127_9062_1_1138 K J) (ec48127_9062_1_1168 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1179 K J) (ec48127_9062_1_1138 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_9062_1_1179 K J) (ec48127_9062_1_1155 K J)) (ec48127_9062_1_1181 K J h)) (ec48127_9062_1_1019 K J))))) (ec48127_9062_1_1136 B K H g J hJ))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_9062_1_1183 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LE.le.{0} Real Real.instLE (ec48127_9062_1_679 K J) (ec48127_9062_1_241 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec48127_9062_1_679 K J) (ec48127_9062_1_241 K J)) (ec48127_9062_1_1182 B K H g J hJ)

omit g in
theorem ec48127_9062_1_1184 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → (∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → (∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) → ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_829 B K H a x z v) (ec48127_9062_1_330 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (hx : ∀ (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (x v)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (hz : ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (@Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing)) (z i)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) J))) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec48127_9062_1_1022 B K H a g x z J hJ hx hz v (ec48127_9062_1_1183 B K H g J hJ)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma size_adjust {x : a.Axis → ℤ} {z : Option a.ι → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (hz : ∀ i, ‖z i‖ ≤ exp (K ^ 2 * J)) (v) :
    ‖a.adjust x (fun i => z (some i) - a.decode x (some i)) v‖ ≤ exp (exp^[2] K * J) := by
  exact (@ec48127_9062_1_2 (ec48127_9062_1_296 (@HAdd.hAdd Int Int Int (@instHAdd Int (@AddZero.toAdd Int (@AddZeroClass.toAddZero Int (@AddMonoid.toAddZeroClass Int (@SubNegMonoid.toAddMonoid Int ec48127_9062_1_289))))) (x v) (ec48127_9062_1_814 B K H a x z v))) (ec48127_9062_1_829 B K H a x z v) (ec48127_9062_1_330 K J) (@norm_add_le Int ec48127_9062_1_220 (x v) (ec48127_9062_1_814 B K H a x z v)) (ec48127_9062_1_1184 B K H a g x z J hJ hx hz v))

/-- Labels decoding to allowed augmented labels again enjoy the lift property. -/
lemma lift_digits {x₀ : a.Axis → ℤ} (hx₀ : a.decode x₀ = a.z₀)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ a.e) :
    ∃ y, a.label (a.decode y) ∧ (∀ v, (ℓ : ℤ) ^ a.s ∣ y v - x₀ v) ∧
      ∀ v, |(y v : ℝ)| ≤ exp (exp^[2] K * liftBound K H ℓ) := by
  obtain ⟨z, good, red, small⟩ := a.lift ℓ hℓ he
  rw [← hx₀] at red
  -- First lift digits by residues.
  let q := (ℓ : ℤ) ^ a.s
  let x : a.Axis → ℤ := fun v => v.elim (z none) (fun _ => x₀ v % q)
  have xb : x none ≡ x₀ none [ZMOD q] := by
    rw [← a.decode_none x₀]
    exact red none
  have hx (v) : x v ≡ x₀ v [ZMOD q] := by
    cases v
    · exact xb
    · exact Int.mod_modEq ..
  -- Then adjust the units digits to give exactly the prescribed augmented lift.
  let t (i) := z (some i) - a.decode x (some i)
  have ht (i) : t i ≡ 0 [ZMOD q] := by
    rw [← sub_self (a.decode x₀ (some i))]
    exact (red (some i)).sub (eval_congr hx _)
  have eq : a.decode (a.adjust x t) = z := by
    funext j
    cases j with
    | none => rw [decode_none, adjust, Option.elim_none, add_zero]; rfl
    | some i => rw [decode_adjust]; exact add_sub_cancel ..
  refine ⟨a.adjust x t, eq.symm ▸ good, ?_, ?_⟩
  · intro v
    apply Int.modEq_iff_dvd.mp
    symm
    rw [← add_zero (x₀ v)]
    refine (hx v).add ?_
    rcases v with _ | ⟨i, j⟩
    · rfl
    rw [Option.elim_some]
    split
    · exact ht i
    · rfl
  · intro v
    rw [← Int.norm_eq_abs]
    simp only [← Int.norm_eq_abs] at small
    apply a.size_adjust g (g.one_le_liftBound _) _ small
    rintro (_ | j)
    · exact small none
    · rw [Int.norm_eq_abs]
      exact g.abs_residue hℓ.pos ((a.hs'.trans g.BK).trans
        (le_self_pow₀ g.oneK (by decide))) _

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

-- Each block has length at most K times its logarithmic size plus one.
omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_0 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

section

def mat (z : Vars' S → ℤ) : Matrix (M S) (M S) ℤ :=
  Matrix.of (fun i j => z (v S i j))

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1579 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_456 (ec27162_4222_1_1352 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_456 ec27162_4222_1_672 (ec27162_4222_1_1352 A D κ H c S) (ec27162_4222_1_1555 A D κ H c S)

omit g in
theorem ec27162_4222_1_1586 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_424 (ec27162_4222_1_1330 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_424 (ec27162_4222_1_77 A) (ec27162_4222_1_1330 A D κ H c S) (ec27162_4222_1_1579 A D κ H c S)

omit g in
theorem ec27162_4222_1_1590 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_403 (ec27162_4222_1_1303 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_403 (ec27162_4222_1_446 A) (ec27162_4222_1_1303 A D κ H c S) (ec27162_4222_1_1586 A D κ H c S)

omit g in
theorem ec27162_4222_1_1594 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_358 (ec27162_4222_1_1255 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_358 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1255 A D κ H c S) (ec27162_4222_1_1590 A D κ H c S)

omit g in
theorem ec27162_4222_1_1598 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_323 (ec27162_4222_1_1225 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_323 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1225 A D κ H c S) (ec27162_4222_1_1594 A D κ H c S)

omit g in
theorem ec27162_4222_1_1602 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_245 (ec27162_4222_1_1193 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_245 A (ec27162_4222_1_1193 A D κ H c S) (ec27162_4222_1_1598 A D κ H c S)

omit g in
theorem ec27162_4222_1_1606 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_160 (ec27162_4222_1_965 A) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_160 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_965 A) (ec27162_4222_1_1602 A D κ H c S)

omit g in
theorem ec27162_4222_1_1608 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762865477119900) ec27162_4222_1_521 (ec27162_4222_1_1413 A D κ H c S) ec27162_4222_1_90 ec27162_4222_1_677 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1417 A D κ H c S ec27162_4222_1_90 (ec27162_4222_1_435 A) ec27162_4222_1_677 (ec27162_4222_1_1606 A D κ H c S)

omit g in
theorem ec27162_4222_1_1619 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S)) (ec27162_4222_1_11 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_476 ec27162_4222_1_222) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1477 A D κ H c B S ec27162_4222_1_222 (ec27162_4222_1_11 A) (ec27162_4222_1_1089 A D κ H c B S) (ec27162_4222_1_1610 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1624 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_435 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 140) ec27162_4222_1_150 (ec27162_4222_1_973 A) (Nat.add ec27162_4222_1_333 ec27162_4222_1_894) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_435 A) (nat_lit 0) (ec27162_4222_1_192 ec27162_4222_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_4222_1_1024 A)) (ec27162_4222_1_1025 A ec27162_4222_1_89 (ec27162_4222_1_435 A) ec27162_4222_1_705 (ec27162_4222_1_1021 A)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_4222_1_1028 A ec27162_4222_1_333 ec27162_4222_1_894 Bool.false Bool.true (ec27162_4222_1_1046 A ec27162_4222_1_164 (nat_lit 0) ec27162_4222_1_223 (ec27162_4222_1_1036 A) (ec27162_4222_1_1022 A (nat_lit 1) ec27162_4222_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140)) (ec27162_4222_1_1388 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec27162_4222_1_164 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))) (ec27162_4222_1_1028 A ec27162_4222_1_415 ec27162_4222_1_688 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_1024 A) ec27162_4222_1_362 Bool.false (nat_lit 32) (ec27162_4222_1_1046 A ec27162_4222_1_475 (nat_lit 0) ec27162_4222_1_274 (ec27162_4222_1_1036 A) (ec27162_4222_1_1022 A ec27162_4222_1_6 ec27162_4222_1_475 ec27162_4222_1_376 (ec27162_4222_1_1316 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec27162_4222_1_79 ec27162_4222_1_676 (Nat.add ec27162_4222_1_339 ec27162_4222_1_472) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_475 (nat_lit 0) (ec27162_4222_1_109 ec27162_4222_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_4222_1_803) (ec27162_4222_1_804 ec27162_4222_1_26 ec27162_4222_1_475 ec27162_4222_1_289 ec27162_4222_1_792) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_4222_1_803 ec27162_4222_1_339 ec27162_4222_1_472 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_4222_1_803 ec27162_4222_1_212 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_4222_1_803 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_4222_1_803) (ec27162_4222_1_801 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec27162_4222_1_1214) ec27162_4222_1_241)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_4222_1_803 ec27162_4222_1_174 ec27162_4222_1_505 ec27162_4222_1_237 ec27162_4222_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_4222_1_803 ec27162_4222_1_102 ec27162_4222_1_156 (nat_lit 69) (ec27162_4222_1_804 (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec27162_4222_1_1214)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec27162_4222_1_803 ec27162_4222_1_475 ec27162_4222_1_197 (nat_lit 100) (ec27162_4222_1_801 ec27162_4222_1_26 ec27162_4222_1_475 ec27162_4222_1_289 ec27162_4222_1_792)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1024 A) (ec27162_4222_1_230 ec27162_4222_1_493) (ec27162_4222_1_435 A) ec27162_4222_1_513 ec27162_4222_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_4222_1_1024 A) ec27162_4222_1_164 ec27162_4222_1_493 ec27162_4222_1_217 ec27162_4222_1_385 (ec27162_4222_1_1025 A (nat_lit 1) ec27162_4222_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140)) (ec27162_4222_1_1388 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1024 A) ec27162_4222_1_475 ec27162_4222_1_310 (nat_lit 33) (ec27162_4222_1_1025 A ec27162_4222_1_6 ec27162_4222_1_475 ec27162_4222_1_376 (ec27162_4222_1_1316 A)))) (ec27162_4222_1_1022 A ec27162_4222_1_89 (ec27162_4222_1_435 A) ec27162_4222_1_705 (ec27162_4222_1_1021 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 33) (nat_lit 0) ec27162_4222_1_102 (ec27162_4222_1_409 A) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000008) ec27162_4222_1_86 (ec27162_4222_1_613 A) (Nat.add ec27162_4222_1_461 ec27162_4222_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8589934592) ec27162_4222_1_102) (ec27162_4222_1_409 A) (Nat.mul (nat_lit 8589934592) ec27162_4222_1_151) (ec27162_4222_1_100 ec27162_4222_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_702 A) ec27162_4222_1_102 ec27162_4222_1_151 (nat_lit 8589934592) (ec27162_4222_1_1247 A)) (ec27162_4222_1_699 A ec27162_4222_1_28 (ec27162_4222_1_409 A) ec27162_4222_1_316 (ec27162_4222_1_697 A)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_702 A) ec27162_4222_1_461 ec27162_4222_1_340 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_702 A) ec27162_4222_1_190 (ec27162_4222_1_409 A) ec27162_4222_1_233 ec27162_4222_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_702 A) ec27162_4222_1_102 ec27162_4222_1_126 (nat_lit 10000000001) (ec27162_4222_1_699 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (ec27162_4222_1_1151 A))) (ec27162_4222_1_698 A ec27162_4222_1_28 (ec27162_4222_1_409 A) ec27162_4222_1_316 (ec27162_4222_1_697 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000012) ec27162_4222_1_130 (ec27162_4222_1_736 A) (Nat.add ec27162_4222_1_506 ec27162_4222_1_666) ec27162_4222_1_190 (ec27162_4222_1_409 A) (Nat.mul (nat_lit 10000000001) ec27162_4222_1_220) (ec27162_4222_1_173 ec27162_4222_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_4222_1_854 A) ec27162_4222_1_102 ec27162_4222_1_220 (nat_lit 10000000001) (ec27162_4222_1_852 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000012)) (ec27162_4222_1_1312 A))) (ec27162_4222_1_850 A ec27162_4222_1_85 (ec27162_4222_1_409 A) (ec27162_4222_1_440 A) (ec27162_4222_1_845 A)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_854 A) ec27162_4222_1_506 ec27162_4222_1_666 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_4222_1_854 A) ec27162_4222_1_193 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_329 ec27162_4222_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_854 A) ec27162_4222_1_102 ec27162_4222_1_235 (nat_lit 10000000000) (ec27162_4222_1_1357 A)) (ec27162_4222_1_852 A ec27162_4222_1_39 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_279 (ec27162_4222_1_1237 A)) (ec27162_4222_1_1300 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_4222_1_854 A) (ec27162_4222_1_227 A) (ec27162_4222_1_409 A) ec27162_4222_1_477 ec27162_4222_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_4222_1_854 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102 ec27162_4222_1_283 ec27162_4222_1_235 (ec27162_4222_1_850 A ec27162_4222_1_39 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_279 (ec27162_4222_1_1237 A)) (ec27162_4222_1_1357 A)) (ec27162_4222_1_852 A ec27162_4222_1_85 (ec27162_4222_1_409 A) (ec27162_4222_1_440 A) (ec27162_4222_1_845 A)) (ec27162_4222_1_246 A))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_702 A) ec27162_4222_1_254 Bool.true (nat_lit 1410065408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_702 A) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_702 A)) (ec27162_4222_1_1247 A) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit g in
theorem ec27162_4222_1_1625 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_435 A) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_435 A) (ec27162_4222_1_1624 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1627 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_162 (ec27162_4222_1_1017 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_162 (ec27162_4222_1_30 B) (ec27162_4222_1_1017 A D κ H c S) (ec27162_4222_1_1620 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1628 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_809 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_766 A D κ H c S)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_766 A D κ H c S) (ec27162_4222_1_260 A D κ H c B K S g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_4222_1_765 A D κ H c S)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_773 A D κ H c S) (ec27162_4222_1_799 A D κ H c S) ((ec27162_4222_1_722 A D κ H c S).1 (ec27162_4222_1_418 A D κ H c S) (ec27162_4222_1_1625 A D κ H c B K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_773 A D κ H c S) (ec27162_4222_1_650 A D κ H c S)))

omit g in
theorem ec27162_4222_1_1629 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_84 (ec27162_4222_1_932 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_84 (ec27162_4222_1_111 A) (ec27162_4222_1_932 A D κ H c S) (ec27162_4222_1_1627 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1634 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328800) ec27162_4222_1_476 (ec27162_4222_1_1474 A D κ H c B S) ec27162_4222_1_43 (ec27162_4222_1_821 A D κ H c S) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1478 A D κ H c B S ec27162_4222_1_43 ec27162_4222_1_102 (ec27162_4222_1_821 A D κ H c S) (ec27162_4222_1_1629 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1682 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1480 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_510) (Nat.add ec27162_4222_1_683 ec27162_4222_1_686) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1486 A D κ H c B S (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_510 ec27162_4222_1_683 ec27162_4222_1_686 (ec27162_4222_1_1477 A D κ H c B S ec27162_4222_1_408 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_1444 A D κ H c B S) (ec27162_4222_1_1587 A D κ H c B S)) (ec27162_4222_1_1485 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_658 (nat_lit 3) (ec27162_4222_1_1477 A D κ H c B S ec27162_4222_1_378 ec27162_4222_1_475 (ec27162_4222_1_1415 A D κ H c B S) (ec27162_4222_1_1595 A D κ H c B S)))

omit g in
theorem ec27162_4222_1_1719 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1425 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_800 A D κ H c S) ec27162_4222_1_509) (Nat.add ec27162_4222_1_643 ec27162_4222_1_603) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1442 A D κ H c S (ec27162_4222_1_800 A D κ H c S) ec27162_4222_1_509 ec27162_4222_1_643 ec27162_4222_1_603 (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_160 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_965 A) (ec27162_4222_1_1602 A D κ H c S)) (ec27162_4222_1_1440 A D κ H c S ec27162_4222_1_475 ec27162_4222_1_576 (nat_lit 2) (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_51 ec27162_4222_1_475 ec27162_4222_1_307 (ec27162_4222_1_1608 A D κ H c S)))

omit g in
theorem ec27162_4222_1_1733 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_716 ec27162_4222_1_755) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1482 A D κ H c B S (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_799 A D κ H c S) ec27162_4222_1_716 ec27162_4222_1_755 (ec27162_4222_1_1479 A D κ H c B S ec27162_4222_1_436 (ec27162_4222_1_836 A D κ H c S) (ec27162_4222_1_1460 A D κ H c B S) (ec27162_4222_1_1574 A D κ H c B S)) (ec27162_4222_1_1477 A D κ H c B S ec27162_4222_1_450 (ec27162_4222_1_799 A D κ H c S) (ec27162_4222_1_1465 A D κ H c B S) (ec27162_4222_1_1476 A D κ H c B S)) (ec27162_4222_1_1628 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1741 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 199)) ec27162_4222_1_1086) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1481 A D κ H c B S ec27162_4222_1_1086 Bool.false (nat_lit 199) (ec27162_4222_1_1733 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1762 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) ec27162_4222_1_1337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_1098 ec27162_4222_1_1337) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1487 A D κ H c B S ec27162_4222_1_1098 ec27162_4222_1_1337 Bool.false Bool.false (ec27162_4222_1_1741 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1786 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_77 A) (ec27162_4222_1_808 A D κ H c S ec27162_4222_1_509) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_776 ec27162_4222_1_986) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1432 A D κ H c S (ec27162_4222_1_77 A) (ec27162_4222_1_808 A D κ H c S ec27162_4222_1_509) ec27162_4222_1_776 ec27162_4222_1_986 (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_424 (ec27162_4222_1_77 A) (ec27162_4222_1_1330 A D κ H c S) (ec27162_4222_1_1579 A D κ H c S)) (ec27162_4222_1_1719 A D κ H c S)

omit g in
theorem ec27162_4222_1_1818 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_1213 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1480 A D κ H c B S) (Nat.add ec27162_4222_1_648 ec27162_4222_1_1056) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1482 A D κ H c B S (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_1213 A D κ H c S) ec27162_4222_1_648 ec27162_4222_1_1056 (ec27162_4222_1_1479 A D κ H c B S ec27162_4222_1_300 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_1127 A D κ H c B S) (ec27162_4222_1_1603 A D κ H c B S)) (ec27162_4222_1_1682 A D κ H c B S)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
theorem ec76064_2162_1_2030 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1276 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 ec76064_2162_1_745) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M ec76064_2162_1_745 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1849 K b R M) (ec76064_2162_1_2023 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2047 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_623 K) ec76064_2162_1_1363 → @Eq.{1} Real (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1357 ec76064_2162_1_1363) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1960 K b R M (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) ec76064_2162_1_1357 ec76064_2162_1_1363 (ec76064_2162_1_1956 K b R M ec76064_2162_1_903 (ec76064_2162_1_660 K) (ec76064_2162_1_1940 K b R M) (ec76064_2162_1_2019 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2053 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (ec76064_2162_1_892 R) ec76064_2162_1_1369 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1252 ec76064_2162_1_1369) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1912 K b R M (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) ec76064_2162_1_1252 ec76064_2162_1_1369 (ec76064_2162_1_2030 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2107 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_252 R) ec76064_2162_1_1422 → @Eq.{1} Real (ec76064_2162_1_491 R) (ec76064_2162_1_252 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1344 ec76064_2162_1_1422) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1960 K b R M (ec76064_2162_1_491 R) (ec76064_2162_1_252 R) ec76064_2162_1_1344 ec76064_2162_1_1422 (ec76064_2162_1_2073 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2113 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_613 K) (ec76064_2162_1_124 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1381 ec76064_2162_1_1362) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M (ec76064_2162_1_124 K) (ec76064_2162_1_613 K) ec76064_2162_1_1381 ec76064_2162_1_1362 (ec76064_2162_1_1961 K b R M (ec76064_2162_1_15 K) ec76064_2162_1_1375 (nat_lit 8) (ec76064_2162_1_1956 K b R M ec76064_2162_1_940 (ec76064_2162_1_15 K) (ec76064_2162_1_1949 K b R M) (ec76064_2162_1_1957 K b R M))) (ec76064_2162_1_1958 K b R M ec76064_2162_1_922 (ec76064_2162_1_613 K) (ec76064_2162_1_1946 K b R M) (ec76064_2162_1_2004 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2114 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1381 ec76064_2162_1_1362) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2113 K b R M (ec76064_2162_1_444 K)

omit [Fintype I] in
theorem ec76064_2162_1_2146 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_2162_1_1649) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1649 Bool.false (nat_lit 131071) (ec76064_2162_1_2114 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2155 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_660 K) ec76064_2162_1_1354 → @Eq.{1} Real (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1338 ec76064_2162_1_1354) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1960 K b R M (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) ec76064_2162_1_1338 ec76064_2162_1_1354 (ec76064_2162_1_2124 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2196 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1357 ec76064_2162_1_1363) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2047 K b R M (ec76064_2162_1_1956 K b R M ec76064_2162_1_922 (ec76064_2162_1_613 K) (ec76064_2162_1_1946 K b R M) (ec76064_2162_1_2004 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2197 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1357 ec76064_2162_1_1363) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2196 K b R M (ec76064_2162_1_620 K)

omit [Fintype I] in
theorem ec76064_2162_1_2229 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_2162_1_1642) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1642 Bool.false (nat_lit 131071) (ec76064_2162_1_2197 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2247 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_1227 K b R) ec76064_2162_1_1539 → @Eq.{1} Real (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1227 K b R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1323 ec76064_2162_1_1539) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1960 K b R M (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1227 K b R) ec76064_2162_1_1323 ec76064_2162_1_1539 (ec76064_2162_1_2216 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2249 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1650 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1648 ec76064_2162_1_1650) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1648 ec76064_2162_1_1650 Bool.false Bool.false (ec76064_2162_1_2229 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2302 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (ec76064_2162_1_540 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 ec76064_2162_1_170) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M ec76064_2162_1_170 (ec76064_2162_1_540 R) ec76064_2162_1_1047 (ec76064_2162_1_2289 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2305 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1338 ec76064_2162_1_1354) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2155 K b R M (ec76064_2162_1_1958 K b R M ec76064_2162_1_903 (ec76064_2162_1_660 K) (ec76064_2162_1_1940 K b R M) (ec76064_2162_1_2019 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2306 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1338 ec76064_2162_1_1354) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2305 K b R M (ec76064_2162_1_1550 K)

omit [Fintype I] in
theorem ec76064_2162_1_2312 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (ec76064_2162_1_540 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 ec76064_2162_1_108) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M ec76064_2162_1_108 (ec76064_2162_1_540 R) ec76064_2162_1_847 (ec76064_2162_1_2296 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2320 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) ec76064_2162_1_669 ec76064_2162_1_986 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_540 R) ec76064_2162_1_669) (Nat.add ec76064_2162_1_963 ec76064_2162_1_986) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1930 K b R M (ec76064_2162_1_540 R) ec76064_2162_1_669 ec76064_2162_1_963 ec76064_2162_1_986 (ec76064_2162_1_2302 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2330 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) ec76064_2162_1_669 ec76064_2162_1_939 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_540 R) ec76064_2162_1_669) (Nat.add ec76064_2162_1_933 ec76064_2162_1_939) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1913 K b R M (ec76064_2162_1_540 R) ec76064_2162_1_669 ec76064_2162_1_933 ec76064_2162_1_939 (ec76064_2162_1_2312 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2334 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_2162_1_1633) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1633 Bool.false (nat_lit 131071) (ec76064_2162_1_2306 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2440 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1648 ec76064_2162_1_1650) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2249 K b R M (ec76064_2162_1_2146 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2442 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_15 K) ec76064_2162_1_1373 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_43 M) (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1217 ec76064_2162_1_1373) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1964 K b R M (ec76064_2162_1_43 M) (ec76064_2162_1_15 K) ec76064_2162_1_1217 ec76064_2162_1_1373 (ec76064_2162_1_2434 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2463 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_43 M) (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1217 ec76064_2162_1_1373) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2442 K b R M (ec76064_2162_1_2003 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2469 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R)) ec76064_2162_1_1167 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1962 K b R M R ec76064_2162_1_1167 (ec76064_2162_1_2455 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2471 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_150 ec76064_2162_1_1019 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add R ec76064_2162_1_150) (Nat.add ec76064_2162_1_1167 ec76064_2162_1_1019) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1959 K b R M R ec76064_2162_1_150 ec76064_2162_1_1167 ec76064_2162_1_1019 (ec76064_2162_1_2455 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2486 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R)) ec76064_2162_1_1167 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R))) (Nat.add ec76064_2162_1_1131 ec76064_2162_1_1167) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1967 K b R M (ec76064_2162_1_1029 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R) ec76064_2162_1_1131 ec76064_2162_1_1167 (ec76064_2162_1_2475 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2489 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_491 R) ec76064_2162_1_1343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R)) (Nat.add ec76064_2162_1_1148 ec76064_2162_1_1343) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1959 K b R M (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R) ec76064_2162_1_1148 ec76064_2162_1_1343 (ec76064_2162_1_2474 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2498 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec76064_2162_1_819)) (Nat.mul (nat_lit 2) ec76064_2162_1_1071) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1961 K b R M ec76064_2162_1_819 ec76064_2162_1_1071 (nat_lit 2) (ec76064_2162_1_2483 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2509 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_150 ec76064_2162_1_1019 → @Eq.{1} Real ec76064_2162_1_848 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1135 ec76064_2162_1_1019) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1960 K b R M ec76064_2162_1_848 ec76064_2162_1_150 ec76064_2162_1_1135 ec76064_2162_1_1019 (ec76064_2162_1_2498 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2510 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_819 ec76064_2162_1_1067 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1164 K b R) ec76064_2162_1_819 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1057 ec76064_2162_1_1067) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1964 K b R M (ec76064_2162_1_1164 K b R) ec76064_2162_1_819 ec76064_2162_1_1057 ec76064_2162_1_1067 (ec76064_2162_1_2500 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2527 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_634 ec76064_2162_1_1043 → @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1018 ec76064_2162_1_1043) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M ec76064_2162_1_150 ec76064_2162_1_634 ec76064_2162_1_1018 ec76064_2162_1_1043 (ec76064_2162_1_2513 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2539 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_540 R) ec76064_2162_1_669) (Nat.add ec76064_2162_1_963 ec76064_2162_1_986) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2320 K b R M (ec76064_2162_1_2336 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2543 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_540 R) ec76064_2162_1_669) (Nat.add ec76064_2162_1_933 ec76064_2162_1_939) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2330 K b R M (ec76064_2162_1_2353 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2544 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R)) (Nat.add ec76064_2162_1_1148 ec76064_2162_1_1343) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2489 K b R M (ec76064_2162_1_2071 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2570 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1244 ec76064_2162_1_1384) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2060 K b R M (ec76064_2162_1_2539 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2574 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1252 ec76064_2162_1_1369) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2053 K b R M (ec76064_2162_1_2543 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2594 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1227 K b R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1323 ec76064_2162_1_1539) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2247 K b R M (ec76064_2162_1_2544 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2597 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1323 ec76064_2162_1_1539) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2594 K b R M (ec76064_2162_1_1218 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2599 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 1)) ec76064_2162_1_1702) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1702 Bool.false (nat_lit 1) (ec76064_2162_1_2597 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2602 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1639 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1705 ec76064_2162_1_1639) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1705 ec76064_2162_1_1639 Bool.false Bool.false (ec76064_2162_1_2599 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2609 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1029 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R))) (Nat.add ec76064_2162_1_1131 ec76064_2162_1_1167) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2486 K b R M (ec76064_2162_1_2469 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2610 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_1164 K b R) ec76064_2162_1_1055 → @Eq.{1} Real (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1052 K b R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1449 ec76064_2162_1_1055) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M (ec76064_2162_1_1052 K b R) (ec76064_2162_1_1164 K b R) ec76064_2162_1_1449 ec76064_2162_1_1055 (ec76064_2162_1_2609 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2613 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add R ec76064_2162_1_150) (Nat.add ec76064_2162_1_1167 ec76064_2162_1_1019) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2471 K b R M (ec76064_2162_1_2514 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2614 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_1164 K b R) ec76064_2162_1_819 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1057 ec76064_2162_1_1067) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2510 K b R M (ec76064_2162_1_2484 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2619 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_848 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1135 ec76064_2162_1_1019) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2509 K b R M (ec76064_2162_1_2514 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2620 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1135 ec76064_2162_1_1019) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2619 K b R M ec76064_2162_1_1411

omit [Fintype I] in
theorem ec76064_2162_1_2621 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1018 ec76064_2162_1_1043) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2527 K b R M (ec76064_2162_1_2507 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2622 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1018 ec76064_2162_1_1043) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2621 K b R M ec76064_2162_1_783

omit [Fintype I] in
theorem ec76064_2162_1_2623 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1415 ec76064_2162_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1415 ec76064_2162_1_1811 Bool.false Bool.false (ec76064_2162_1_2620 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2624 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 2784255)) ec76064_2162_1_1397) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1397 Bool.false (nat_lit 2784255) (ec76064_2162_1_2622 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2625 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1632 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1406 ec76064_2162_1_1632) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1406 ec76064_2162_1_1632 Bool.false Bool.false (ec76064_2162_1_2624 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2631 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_491 R) (ec76064_2162_1_252 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1344 ec76064_2162_1_1422) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2107 K b R M (ec76064_2162_1_2613 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2632 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1344 ec76064_2162_1_1422) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2631 K b R M (ec76064_2162_1_222 R)

omit [Fintype I] in
theorem ec76064_2162_1_2650 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 5)) ec76064_2162_1_1664) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1664 Bool.false (nat_lit 5) (ec76064_2162_1_2632 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2651 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1668 ec76064_2162_1_1794) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1668 ec76064_2162_1_1794 Bool.false Bool.false (ec76064_2162_1_2650 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2652 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1705 ec76064_2162_1_1639) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2602 K b R M (ec76064_2162_1_2334 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2666 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1052 K b R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1449 ec76064_2162_1_1055) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2610 K b R M (ec76064_2162_1_2499 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2667 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1449 ec76064_2162_1_1055) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2666 K b R M (ec76064_2162_1_1048 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2668 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 1)) ec76064_2162_1_1628) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1628 Bool.false (nat_lit 1) (ec76064_2162_1_2667 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2670 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1668 ec76064_2162_1_1794) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2651 K b R M (ec76064_2162_1_2440 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2679 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1415 ec76064_2162_1_1811) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2623 K b R M (ec76064_2162_1_2652 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2680 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1844 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1838 ec76064_2162_1_1844) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1838 ec76064_2162_1_1844 Bool.false Bool.false (ec76064_2162_1_2679 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2684 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1406 ec76064_2162_1_1632) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2625 K b R M (ec76064_2162_1_2668 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2687 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1838 ec76064_2162_1_1844) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2680 K b R M (ec76064_2162_1_2670 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2814 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_205 (ec76064_2162_1_1715 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2776 K b R M

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

/-- Loss affordable at several separate stages. -/
def margin : ℝ := 1 / (4 * g.C)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_85

@[reducible] noncomputable def ec74239_1292_1_128 :
    Nat :=
  ec74239_1292_1_89 ec74239_1292_1_54

@[reducible] noncomputable def ec74239_1292_1_129 :
    Nat :=
  ec74239_1292_1_89 ec74239_1292_1_63

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


