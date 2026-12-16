-- Prove2me | Definitions.hex_a4.hex_6c.Def_OAIQ844VE235
-- name    : OAIQ844VE235
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:54:40.171188+00:00
-- url     : https://prove2.me/theorems/a46c4d39-ed56-5793-a840-2fc6fba676e8
-- title:
--   Definitions bundle OAIQ844VE235 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 686 declarations of OpenAI's Lean: 331 definitions and 355 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1037`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1040`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1048`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1061`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1064`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1070`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1073`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1075`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1081`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1085`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1091`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1097`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1145` and 291 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE222`, `OAIQ844VE223` and `OAIQ844VE225` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE248`, `OAIQ844VE249`, `OAIQ844VE250`, `OAIQ844VE251` and `OAIQ844VE253`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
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
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_3f.hex_a1.Def_OAIQ844VE222
import Definitions.hex_99.hex_01.Def_OAIQ844VE223
import Definitions.hex_1f.hex_85.Def_OAIQ844VE225

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec70422_1646_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_356

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_373 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_356

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_381 :
    Nat :=
  ec70422_1646_1_373 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_382 :
    Nat :=
  ec70422_1646_1_372 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_400 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_401 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_382

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_403 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1646_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_408 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_415 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_422 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1646_1_408

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_423 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_429 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_431 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_433 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 204170)) ec70422_1646_1_401

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_437 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_444 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_448 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_446

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_450 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_452 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_446

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_453 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_455 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1646_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_456 :
    Nat :=
  ec70422_1646_1_450 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_458 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1646_1_437

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_459 :
    Nat :=
  ec70422_1646_1_448 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_460 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_465 :
    Nat :=
  ec70422_1646_1_453 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_467 :
    Nat :=
  ec70422_1646_1_452 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_468 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_469 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_472 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_477 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_478 :
    Nat :=
  ec70422_1646_1_472 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_479 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_480 :
    Nat :=
  ec70422_1646_1_469 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_481 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_482 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_484 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_488 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1646_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_489 :
    Nat :=
  Nat.mul (nat_lit 70) ec70422_1646_1_465

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_490 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_24

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_491 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70422_1646_1_456

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_492 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_34

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_493 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70422_1646_1_459

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_494 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_465

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_495 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1646_1_465

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_497 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_503 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70422_1646_1_480

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_504 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_283

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_505 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_283

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_506 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_507 :
    Nat :=
  ec70422_1646_1_497 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_509 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_510 :
    Nat :=
  Nat.mul (nat_lit 70) ec70422_1646_1_478

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_514 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_515 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_478

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_516 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_2

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_517 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_518 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_525 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657599)) ec70422_1646_1_477

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_526 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1934280850214804836691476479)) ec70422_1646_1_494

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_531 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_518

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_534 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_536 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_538 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_539 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_542 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_545 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_546 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_506

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_547 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_548 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec70422_1646_1_507

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_549 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_550 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_504

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_551 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_507

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_553 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_558 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 922337203685477580729)) ec70422_1646_1_515

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_570 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_572 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_573 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_574 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_575 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_578 :
    Nat :=
  ec70422_1646_1_372 ec70422_1646_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_580 :
    Nat :=
  ec70422_1646_1_373 ec70422_1646_1_332

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_582 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_549

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_583 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_536

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_584 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_585 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_547

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_586 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_588 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1646_1_538

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_589 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19342757773601845663498239)) ec70422_1646_1_551

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_590 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_531

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_591 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_546

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_598 :
    Nat :=
  Nat.mul (nat_lit 1) ec70422_1646_1_570

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_599 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_600 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1646_1_578

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_602 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_164

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_604 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_164

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_605 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_608 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_574

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_609 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_610 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_613 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_617 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_582

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_618 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_621 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_622 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_623 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_626 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_627 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_278

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_628 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_278

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_639 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_250

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_643 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_645 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_282

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_646 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_313

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_648 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_282

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_649 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_313

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_661 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_336

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_663 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_664 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_665 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_672 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_273

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_673 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_679 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_359

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_681 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_352

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_683 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_686 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_330

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_687 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_359

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_688 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_330

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_692 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_352

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_697 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_700 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_701 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_704 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_707 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_709 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_710 :
    Nat :=
  Nat.add ec70422_1646_1_403 ec70422_1646_1_429

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_711 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_338

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_714 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_717 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_718 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_407

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_719 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_345

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_721 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_722 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_392

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_723 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1646_1_704

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_725 :
    Nat :=
  Nat.mul (nat_lit 65536) ec70422_1646_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_726 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_727 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2958)) ec70422_1646_1_710

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_732 :
    Nat :=
  ec70422_1646_1_450 ec70422_1646_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_733 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1646_1_718

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_734 :
    Nat :=
  ec70422_1646_1_448 ec70422_1646_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_739 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_379

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_740 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_405

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_741 :
    Nat :=
  ec70422_1646_1_453 ec70422_1646_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_743 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_405

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_744 :
    Nat :=
  ec70422_1646_1_452 ec70422_1646_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_749 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_752 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_428

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_758 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_428

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_760 :
    Nat :=
  Nat.add ec70422_1646_1_455 ec70422_1646_1_431

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_783 :
    Nat :=
  ec70422_1646_1_472 ec70422_1646_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_784 :
    Nat :=
  ec70422_1646_1_469 ec70422_1646_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_785 :
    Nat :=
  Nat.add ec70422_1646_1_408 ec70422_1646_1_505

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_796 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_803 :
    Nat :=
  Nat.add ec70422_1646_1_468 ec70422_1646_1_437

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_807 :
    Nat :=
  ec70422_1646_1_4 ec70422_1646_1_760

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_818 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_436

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_823 :
    Nat :=
  ec70422_1646_1_6 ec70422_1646_1_785

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_824 :
    Nat :=
  ec70422_1646_1_6 ec70422_1646_1_803

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_829 :
    Nat :=
  ec70422_1646_1_497 ec70422_1646_1_462

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_830 :
    Nat :=
  Nat.add ec70422_1646_1_539 ec70422_1646_1_415

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_833 :
    Nat :=
  Nat.add ec70422_1646_1_479 ec70422_1646_1_460

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_834 :
    Nat :=
  Nat.mul (nat_lit 6) ec70422_1646_1_818

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_845 :
    Nat :=
  ec70422_1646_1_6 ec70422_1646_1_833

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_849 :
    Nat :=
  Nat.add ec70422_1646_1_422 ec70422_1646_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_850 :
    Nat :=
  Nat.add ec70422_1646_1_553 ec70422_1646_1_458

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_855 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 349)) ec70422_1646_1_849

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_856 :
    Nat :=
  ec70422_1646_1_4 ec70422_1646_1_850

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_857 :
    Nat :=
  Nat.add ec70422_1646_1_585 ec70422_1646_1_489

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_860 :
    Nat :=
  Nat.add ec70422_1646_1_610 ec70422_1646_1_484

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_861 :
    Nat :=
  Nat.add ec70422_1646_1_599 ec70422_1646_1_482

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_862 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575)) ec70422_1646_1_857

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_863 :
    Nat :=
  Nat.add ec70422_1646_1_493 ec70422_1646_1_618

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_864 :
    Nat :=
  Nat.add ec70422_1646_1_628 ec70422_1646_1_495

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_865 :
    Nat :=
  Nat.add ec70422_1646_1_491 ec70422_1646_1_628

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_866 :
    Nat :=
  Nat.add ec70422_1646_1_550 ec70422_1646_1_580

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_868 :
    Nat :=
  Nat.add ec70422_1646_1_526 ec70422_1646_1_590

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_869 :
    Nat :=
  Nat.add ec70422_1646_1_608 ec70422_1646_1_510

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_870 :
    Nat :=
  Nat.add ec70422_1646_1_586 ec70422_1646_1_542

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_871 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_861

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_872 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_860

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_873 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 104857574)) ec70422_1646_1_865

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_874 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_863

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_876 :
    Nat :=
  Nat.add ec70422_1646_1_665 ec70422_1646_1_488

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_877 :
    Nat :=
  Nat.add ec70422_1646_1_517 ec70422_1646_1_646

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_880 :
    Nat :=
  Nat.add ec70422_1646_1_673 ec70422_1646_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_881 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_877

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_883 :
    Nat :=
  Nat.add ec70422_1646_1_627 ec70422_1646_1_613

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_884 :
    Nat :=
  Nat.add ec70422_1646_1_503 ec70422_1646_1_686

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_887 :
    Nat :=
  Nat.add ec70422_1646_1_575 ec70422_1646_1_643

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_888 :
    Nat :=
  Nat.add ec70422_1646_1_621 ec70422_1646_1_605

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_889 :
    Nat :=
  Nat.add ec70422_1646_1_514 ec70422_1646_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_891 :
    Nat :=
  Nat.add ec70422_1646_1_672 ec70422_1646_1_548

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_892 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_880

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_894 :
    Nat :=
  Nat.add ec70422_1646_1_588 ec70422_1646_1_665

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_895 :
    Nat :=
  Nat.add ec70422_1646_1_648 ec70422_1646_1_598

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_898 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_889

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_899 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_888

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_900 :
    Nat :=
  ec70422_1646_1_26 ec70422_1646_1_887

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_901 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec70422_1646_1_884

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_902 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_883

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_905 :
    Nat :=
  Nat.add ec70422_1646_1_732 ec70422_1646_1_492

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_906 :
    Nat :=
  Nat.add ec70422_1646_1_734 ec70422_1646_1_490

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_909 :
    Nat :=
  Nat.add ec70422_1646_1_423 ec70422_1646_1_830

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_910 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_905

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_911 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_906

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_915 :
    Nat :=
  Nat.add ec70422_1646_1_572 ec70422_1646_1_717

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_916 :
    Nat :=
  Nat.add ec70422_1646_1_545 ec70422_1646_1_743

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_917 :
    Nat :=
  ec70422_1646_1_4 ec70422_1646_1_909

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_921 :
    Nat :=
  Nat.add ec70422_1646_1_784 ec70422_1646_1_509

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_922 :
    Nat :=
  Nat.add ec70422_1646_1_626 ec70422_1646_1_707

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_924 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_915

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_930 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_916

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_936 :
    Nat :=
  Nat.add ec70422_1646_1_661 ec70422_1646_1_692

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_942 :
    Nat :=
  Nat.add ec70422_1646_1_688 ec70422_1646_1_664

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_943 :
    Nat :=
  Nat.add ec70422_1646_1_740 ec70422_1646_1_604

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_946 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_921

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_948 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_922

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_949 :
    Nat :=
  Nat.add ec70422_1646_1_855 ec70422_1646_1_433

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_950 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_943

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_952 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_942

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_955 :
    Nat :=
  Nat.add ec70422_1646_1_534 ec70422_1646_1_829

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_958 :
    Nat :=
  Nat.add ec70422_1646_1_752 ec70422_1646_1_623

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_961 :
    Nat :=
  ec70422_1646_1_39 ec70422_1646_1_955

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_964 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_958

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_967 :
    Nat :=
  Nat.add ec70422_1646_1_700 ec70422_1646_1_714

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_968 :
    Nat :=
  Nat.add ec70422_1646_1_681 ec70422_1646_1_741

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_970 :
    Nat :=
  Nat.add ec70422_1646_1_709 ec70422_1646_1_722

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_976 :
    Nat :=
  Nat.add ec70422_1646_1_733 ec70422_1646_1_701

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_977 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_970

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_979 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_968

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_980 :
    Nat :=
  Nat.add ec70422_1646_1_726 ec70422_1646_1_744

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_981 :
    Nat :=
  Nat.add ec70422_1646_1_866 ec70422_1646_1_481

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_984 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec70422_1646_1_976

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_986 :
    Nat :=
  ec70422_1646_1_6 ec70422_1646_1_981

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_989 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_980

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_995 :
    Nat :=
  Nat.add ec70422_1646_1_739 ec70422_1646_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1010 :
    Nat :=
  Nat.add ec70422_1646_1_783 ec70422_1646_1_758

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1012 :
    Nat :=
  Nat.add ec70422_1646_1_617 ec70422_1646_1_869

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1018 :
    Nat :=
  Nat.add ec70422_1646_1_663 ec70422_1646_1_870

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1020 :
    Nat :=
  ec70422_1646_1_26 ec70422_1646_1_1018

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1022 :
    Nat :=
  Nat.add ec70422_1646_1_591 ec70422_1646_1_899

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1024 :
    Nat :=
  Nat.add ec70422_1646_1_602 ec70422_1646_1_895

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1030 :
    Nat :=
  Nat.add ec70422_1646_1_725 ec70422_1646_1_864

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1032 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_1024

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1033 :
    Nat :=
  Nat.add ec70422_1646_1_807 ec70422_1646_1_856

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1036 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec70422_1646_1_1030

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1037 :
    Nat :=
  Nat.add ec70422_1646_1_723 ec70422_1646_1_876

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1040 :
    Nat :=
  Nat.add ec70422_1646_1_649 ec70422_1646_1_936

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1041 :
    Nat :=
  ec70422_1646_1_11 ec70422_1646_1_1040

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1048 :
    Nat :=
  Nat.add ec70422_1646_1_679 ec70422_1646_1_967

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1050 :
    Nat :=
  Nat.add ec70422_1646_1_824 ec70422_1646_1_917

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1051 :
    Nat :=
  Nat.add ec70422_1646_1_558 ec70422_1646_1_1012

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1053 :
    Nat :=
  ec70422_1646_1_0 ec70422_1646_1_1048

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1061 :
    Nat :=
  Nat.add ec70422_1646_1_645 ec70422_1646_1_1010

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1063 :
    Nat :=
  Nat.add ec70422_1646_1_525 ec70422_1646_1_1022

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1064 :
    Nat :=
  Nat.add ec70422_1646_1_871 ec70422_1646_1_898

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1068 :
    Nat :=
  Nat.add ec70422_1646_1_874 ec70422_1646_1_894

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1070 :
    Nat :=
  ec70422_1646_1_9 ec70422_1646_1_1061

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1073 :
    Nat :=
  Nat.add ec70422_1646_1_910 ec70422_1646_1_872

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1075 :
    Nat :=
  Nat.add ec70422_1646_1_873 ec70422_1646_1_924

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1081 :
    Nat :=
  Nat.add ec70422_1646_1_845 ec70422_1646_1_986

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1082 :
    Nat :=
  Nat.add ec70422_1646_1_892 ec70422_1646_1_930

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1085 :
    Nat :=
  Nat.add ec70422_1646_1_901 ec70422_1646_1_948

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1086 :
    Nat :=
  Nat.add ec70422_1646_1_727 ec70422_1646_1_1033

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1091 :
    Nat :=
  Nat.add ec70422_1646_1_902 ec70422_1646_1_984

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1097 :
    Nat :=
  Nat.add ec70422_1646_1_952 ec70422_1646_1_964

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1098 :
    Nat :=
  Nat.add ec70422_1646_1_977 ec70422_1646_1_946

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1099 :
    Nat :=
  Nat.add ec70422_1646_1_1036 ec70422_1646_1_868

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1102 :
    Nat :=
  Nat.add ec70422_1646_1_823 ec70422_1646_1_1050

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1105 :
    Nat :=
  Nat.add ec70422_1646_1_881 ec70422_1646_1_1041

omit [Fintype I] in
theorem ec70422_1646_1_1107 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)

omit [Fintype I] in
theorem ec70422_1646_1_1108 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_356 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)

omit [Fintype I] in
theorem ec70422_1646_1_1109 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_356 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)

omit [Fintype I] in
theorem ec70422_1646_1_1110 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_356 (ec70422_1646_1_1100 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)

omit [Fintype I] in
theorem ec70422_1646_1_1112 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1111 n)

omit [Fintype I] in
theorem ec70422_1646_1_1113 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1111 n)

omit [Fintype I] in
theorem ec70422_1646_1_1114 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1111 n)

omit [Fintype I] in
theorem ec70422_1646_1_1115 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1111 n)

omit [Fintype I] in
theorem ec70422_1646_1_1116 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1111 n)

omit [Fintype I] in
theorem ec70422_1646_1_1117 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1111 n)

omit [Fintype I] in
theorem ec70422_1646_1_1118 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1111 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1121 :
    Nat :=
  Nat.add ec70422_1646_1_1020 ec70422_1646_1_989

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1130 :
    Nat :=
  Nat.add ec70422_1646_1_911 ec70422_1646_1_1064

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1139 :
    Nat :=
  Nat.add ec70422_1646_1_862 ec70422_1646_1_1091

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1140 :
    Nat :=
  Nat.add ec70422_1646_1_979 ec70422_1646_1_1073

omit [Fintype I] in
theorem ec70422_1646_1_1142 :
    ∀ (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) ec70422_1646_1_388 ec70422_1646_1_400 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1111 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1646_1_388) (Nat.mul n_1 ec70422_1646_1_400) :=
  fun (n : Real) ↦ ec70422_1646_1_1118 n ec70422_1646_1_388 ec70422_1646_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1143 :
    Nat :=
  Nat.add ec70422_1646_1_950 ec70422_1646_1_1082

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1145 :
    Nat :=
  Nat.add ec70422_1646_1_949 ec70422_1646_1_1086

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1147 :
    Nat :=
  Nat.add ec70422_1646_1_1053 ec70422_1646_1_1037

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1148 :
    Nat :=
  Nat.add ec70422_1646_1_1070 ec70422_1646_1_1032

omit [Fintype I] in
theorem ec70422_1646_1_1152 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) ec70422_1646_1_909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.mul (Nat.succ (nat_lit 1599)) ec70422_1646_1_909) Bool.false :=
  fun (n : Real) ↦ ec70422_1646_1_1115 n ec70422_1646_1_909 Bool.false (nat_lit 1599)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1154 :
    Nat :=
  Nat.add ec70422_1646_1_900 ec70422_1646_1_1121

omit [Fintype I] in
theorem ec70422_1646_1_1164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_189 (nat_lit 1)) :=
  ec70422_1646_1_750 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec70422_1646_1_1151

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1168 :
    Nat :=
  Nat.add ec70422_1646_1_1081 ec70422_1646_1_1102

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1169 :
    Nat :=
  Nat.add ec70422_1646_1_1105 ec70422_1646_1_1075

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1170 :
    Nat :=
  Nat.add ec70422_1646_1_1097 ec70422_1646_1_1098

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1180 :
    Nat :=
  Nat.add ec70422_1646_1_1147 ec70422_1646_1_1068

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1183 :
    Nat :=
  Nat.add ec70422_1646_1_1085 ec70422_1646_1_1148

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1184 :
    Nat :=
  Nat.add ec70422_1646_1_1099 ec70422_1646_1_1139

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1186 :
    Nat :=
  Nat.add ec70422_1646_1_1063 ec70422_1646_1_1154

omit [Fintype I] in
theorem ec70422_1646_1_1187 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_440 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1188 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1189 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) d t :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1191 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_440 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1193 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1194 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1195 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1196 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1197 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1198 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add k l) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1199 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1200 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1201 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1202 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1190 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1211 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_89 ec70422_1646_1_465 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70422_1646_1_89) (Nat.mul n_1 ec70422_1646_1_465) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1193 n K I ec_h0 ec70422_1646_1_89 ec70422_1646_1_465

omit [Fintype I] in
theorem ec70422_1646_1_1215 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_446 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1217 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) d t :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1218 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1219 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_446 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1220 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1221 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1222 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1223 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1224 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1225 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1226 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1227 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add k l) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1216 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1228 :
    Nat :=
  Nat.add ec70422_1646_1_1051 ec70422_1646_1_1170

omit [Fintype I] in
theorem ec70422_1646_1_1246 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1247 :
    ∀ (n K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) d t :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1248 :
    ∀ (n K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 d) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1249 :
    ∀ (n K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486 d) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1251 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add k l) Bool.true :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1252 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1253 :
    ∀ (n K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1254 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add k l) Bool.false :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1255 :
    ∀ (n K x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1256 :
    ∀ (n K x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1257 :
    ∀ (n K : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1258 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add k l) Bool.false :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1259 :
    ∀ (n K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add k l) Bool.false :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1245 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1260 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)) ec70422_1646_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_158 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1646_1_928 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68040)) (ec70422_1646_1_1213 n)

omit [Fintype I] in
theorem ec70422_1646_1_1262 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1263 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1264 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) d t :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1265 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1266 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1267 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add k l) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1268 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1269 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1270 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1271 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1272 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1273 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add k l) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1274 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1275 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1261 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1276 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)) (ec70422_1646_1_666 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_117 (nat_lit 1)) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_991 n I ec_h0 (nat_lit 1) (ec70422_1646_1_666 n I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec70422_1646_1_1207 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1277 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_332 (ec70422_1646_1_1088 n) :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_332 ec70422_1646_1_44 (ec70422_1646_1_1088 n) (ec70422_1646_1_1110 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1278 :
    Nat :=
  Nat.add ec70422_1646_1_1140 ec70422_1646_1_1169

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1280 :
    Nat :=
  Nat.add ec70422_1646_1_1130 ec70422_1646_1_1180

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1281 :
    Nat :=
  Nat.add ec70422_1646_1_1143 ec70422_1646_1_1183

omit [Fintype I] in
theorem ec70422_1646_1_1285 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)) (Nat.add ec70422_1646_1_1145 ec70422_1646_1_1168) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3862684) ec70422_1646_1_356 (Nat.add ec70422_1646_1_1145 ec70422_1646_1_1168)) Bool.true → False :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) (Nat.add ec70422_1646_1_1145 ec70422_1646_1_1168)

omit [Fintype I] in
theorem ec70422_1646_1_1287 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_315 (ec70422_1646_1_1044 n) :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_315 (ec70422_1646_1_371 n) (ec70422_1646_1_1044 n) (ec70422_1646_1_1277 n)

omit [Fintype I] in
theorem ec70422_1646_1_1293 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_388 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579 (Nat.add ec70422_1646_1_261 ec70422_1646_1_384) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_388 (nat_lit 0) (ec70422_1646_1_98 ec70422_1646_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_1646_1_657) (ec70422_1646_1_660 ec70422_1646_1_1 ec70422_1646_1_388 ec70422_1646_1_205 ec70422_1646_1_653) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_657 ec70422_1646_1_261 ec70422_1646_1_384 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_657 ec70422_1646_1_168 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1646_1_657 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1646_1_657) (ec70422_1646_1_656 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec70422_1646_1_1025) ec70422_1646_1_190)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_657 ec70422_1646_1_128 ec70422_1646_1_409 ec70422_1646_1_195 ec70422_1646_1_221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_657 ec70422_1646_1_89 ec70422_1646_1_99 (nat_lit 69) (ec70422_1646_1_660 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec70422_1646_1_1025)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_657 ec70422_1646_1_388 ec70422_1646_1_180 (nat_lit 100) (ec70422_1646_1_656 ec70422_1646_1_1 ec70422_1646_1_388 ec70422_1646_1_205 ec70422_1646_1_653)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

omit [Fintype I] in
theorem ec70422_1646_1_1296 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_419 (ec70422_1646_1_1174 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_419 (ec70422_1646_1_87 K) (ec70422_1646_1_1174 n K I ec_h0) (ec70422_1646_1_1188 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1297 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_283 (ec70422_1646_1_1029 n) :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_283 ec70422_1646_1_46 (ec70422_1646_1_1029 n) (ec70422_1646_1_1287 n)

omit [Fintype I] in
theorem ec70422_1646_1_1298 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_426 (ec70422_1646_1_1203 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_426 (ec70422_1646_1_87 K) (ec70422_1646_1_1203 n K I ec_h0) (ec70422_1646_1_1218 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1300 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_462 (ec70422_1646_1_1210 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_462 (ec70422_1646_1_399 n) (ec70422_1646_1_1210 n K) (ec70422_1646_1_1246 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1301 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_232 (ec70422_1646_1_987 n) :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_232 ec70422_1646_1_43 (ec70422_1646_1_987 n) (ec70422_1646_1_1297 n)

omit [Fintype I] in
theorem ec70422_1646_1_1302 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_439 (ec70422_1646_1_1243 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_439 (ec70422_1646_1_87 K) (ec70422_1646_1_1243 n K I ec_h0) (ec70422_1646_1_1262 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1303 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_179 (ec70422_1646_1_875 n) :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_179 ec70422_1646_1_390 (ec70422_1646_1_875 n) (ec70422_1646_1_1301 n)

omit [Fintype I] in
theorem ec70422_1646_1_1304 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_407 (ec70422_1646_1_1167 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_407 (ec70422_1646_1_12 n) (ec70422_1646_1_1167 n K I ec_h0) (ec70422_1646_1_1296 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1305 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_104 (ec70422_1646_1_843 n) :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_104 (ec70422_1646_1_12 n) (ec70422_1646_1_843 n) (ec70422_1646_1_1303 n)

omit [Fintype I] in
theorem ec70422_1646_1_1306 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)) (ec70422_1646_1_12 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_356 ec70422_1646_1_104) :=
  fun (n : Real) ↦ ec70422_1646_1_1109 n ec70422_1646_1_104 (ec70422_1646_1_12 n) (ec70422_1646_1_843 n) (ec70422_1646_1_1303 n)

omit [Fintype I] in
theorem ec70422_1646_1_1307 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_412 (ec70422_1646_1_1178 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_412 (ec70422_1646_1_353 K) (ec70422_1646_1_1178 n K I ec_h0) (ec70422_1646_1_1298 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1309 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_56 ec70422_1646_1_567 :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_56 (ec70422_1646_1_375 n) ec70422_1646_1_567 (ec70422_1646_1_1305 n)

omit [Fintype I] in
theorem ec70422_1646_1_1310 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_436 (ec70422_1646_1_1192 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_436 (ec70422_1646_1_12 n) (ec70422_1646_1_1192 n K) (ec70422_1646_1_1300 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1311 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_356 ec70422_1646_1_14) :=
  fun (n : Real) ↦ ec70422_1646_1_1108 n ec70422_1646_1_14 ec70422_1646_1_388 ec70422_1646_1_223 (ec70422_1646_1_1309 n)

omit [Fintype I] in
theorem ec70422_1646_1_1312 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n)) ec70422_1646_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_356 ec70422_1646_1_14) :=
  fun (n : Real) ↦ ec70422_1646_1_1109 n ec70422_1646_1_14 ec70422_1646_1_388 ec70422_1646_1_223 (ec70422_1646_1_1309 n)

omit [Fintype I] in
theorem ec70422_1646_1_1313 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3862684) ec70422_1646_1_356 (ec70422_1646_1_1100 n) ec70422_1646_1_14 ec70422_1646_1_223 :=
  fun (n : Real) ↦ ec70422_1646_1_1107 n ec70422_1646_1_14 ec70422_1646_1_388 ec70422_1646_1_223 (ec70422_1646_1_1309 n)

omit [Fintype I] in
theorem ec70422_1646_1_1314 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_428 (ec70422_1646_1_1208 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_428 (ec70422_1646_1_576 n) (ec70422_1646_1_1208 n K I ec_h0) (ec70422_1646_1_1302 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1315 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_389 (ec70422_1646_1_1159 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_389 (ec70422_1646_1_375 n) (ec70422_1646_1_1159 n K I ec_h0) (ec70422_1646_1_1304 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1316 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_386 (ec70422_1646_1_1163 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_386 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1163 n K I ec_h0) (ec70422_1646_1_1307 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1318 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_430 (ec70422_1646_1_1177 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_430 (ec70422_1646_1_375 n) (ec70422_1646_1_1177 n K) (ec70422_1646_1_1310 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1319 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_352 (ec70422_1646_1_1150 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_352 (ec70422_1646_1_353 K) (ec70422_1646_1_1150 n K I ec_h0) (ec70422_1646_1_1315 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1320 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_405 (ec70422_1646_1_1171 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_405 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1171 n K I ec_h0) (ec70422_1646_1_1314 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1321 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_359 (ec70422_1646_1_1144 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_359 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1144 n K I ec_h0) (ec70422_1646_1_1316 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1322 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_666 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) (ec70422_1646_1_322 ec70422_1646_1_702) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_666 n I ec_h0) (nat_lit 0) ec70422_1646_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1646_1_1001 n I ec_h0)) (ec70422_1646_1_993 n I ec_h0 (nat_lit 1) (ec70422_1646_1_666 n I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1646_1_1206 n I ec_h0)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec70422_1646_1_1006 n I ec_h0 ec70422_1646_1_312 ec70422_1646_1_702 Bool.false Bool.false (ec70422_1646_1_1008 n I ec_h0 (ec70422_1646_1_496 n) (nat_lit 0) ec70422_1646_1_284 (ec70422_1646_1_1004 n I ec_h0) (ec70422_1646_1_999 n I ec_h0 ec70422_1646_1_59 (ec70422_1646_1_496 n) (ec70422_1646_1_826 n I ec_h0) (ec70422_1646_1_1000 n I ec_h0)) (ec70422_1646_1_475 n)) (ec70422_1646_1_1006 n I ec_h0 ec70422_1646_1_302 ec70422_1646_1_541 Bool.false Bool.false (ec70422_1646_1_1008 n I ec_h0 (ec70422_1646_1_81 I ec_h0) (nat_lit 0) ec70422_1646_1_203 (ec70422_1646_1_1004 n I ec_h0) (ec70422_1646_1_999 n I ec_h0 ec70422_1646_1_20 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_713 n I ec_h0) (ec70422_1646_1_1155 n I ec_h0)) (ec70422_1646_1_48 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1646_1_1001 n I ec_h0) (ec70422_1646_1_607 n I ec_h0) (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_417 ec70422_1646_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1646_1_1001 n I ec_h0) (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0) ec70422_1646_1_293 ec70422_1646_1_219 (ec70422_1646_1_993 n I ec_h0 ec70422_1646_1_59 (ec70422_1646_1_496 n) (ec70422_1646_1_826 n I ec_h0) (ec70422_1646_1_1000 n I ec_h0)) (ec70422_1646_1_993 n I ec_h0 ec70422_1646_1_20 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_713 n I ec_h0) (ec70422_1646_1_1155 n I ec_h0))) (ec70422_1646_1_999 n I ec_h0 (nat_lit 1) (ec70422_1646_1_666 n I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1646_1_1206 n I ec_h0)) (ec70422_1646_1_603 n I ec_h0))))

omit [Fintype I] in
theorem ec70422_1646_1_1325 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_336 (ec70422_1646_1_1126 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_336 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1126 n K I ec_h0) (ec70422_1646_1_1319 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1326 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_406 (ec70422_1646_1_1166 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_406 (ec70422_1646_1_353 K) (ec70422_1646_1_1166 n K) (ec70422_1646_1_1318 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1327 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_392 (ec70422_1646_1_1162 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_392 (ec70422_1646_1_344 n) (ec70422_1646_1_1162 n K I ec_h0) (ec70422_1646_1_1320 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1328 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_326 (ec70422_1646_1_1101 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_326 (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_1101 n K I ec_h0) (ec70422_1646_1_1321 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1329 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)) (ec70422_1646_1_666 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_446 ec70422_1646_1_326) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_326 (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_1101 n K I ec_h0) (ec70422_1646_1_1321 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1330 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) ec70422_1646_1_1050 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_823 ec70422_1646_1_1050) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_823 ec70422_1646_1_1050 Bool.false Bool.false (ec70422_1646_1_1115 n ec70422_1646_1_785 Bool.false (nat_lit 89599) (ec70422_1646_1_1116 n ec70422_1646_1_388 ec70422_1646_1_46 ec70422_1646_1_408 ec70422_1646_1_505 (ec70422_1646_1_1311 n) (ec70422_1646_1_1109 n ec70422_1646_1_283 ec70422_1646_1_46 (ec70422_1646_1_1029 n) (ec70422_1646_1_1287 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

omit [Fintype I] in
theorem ec70422_1646_1_1331 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_313 (ec70422_1646_1_1049 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_313 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1049 n K I ec_h0) (ec70422_1646_1_1325 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1333 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_379 (ec70422_1646_1_1157 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_379 (ec70422_1646_1_519 n) (ec70422_1646_1_1157 n K) (ec70422_1646_1_1326 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1334 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_311 (ec70422_1646_1_1065 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_311 (ec70422_1646_1_552 n) (ec70422_1646_1_1065 n K I ec_h0) (ec70422_1646_1_1328 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1335 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (ec70422_1646_1_340 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_440 ec70422_1646_1_278) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_278 (ec70422_1646_1_340 n) (ec70422_1646_1_1015 n K I ec_h0) (ec70422_1646_1_1331 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1336 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_278 (ec70422_1646_1_1015 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_278 (ec70422_1646_1_340 n) (ec70422_1646_1_1015 n K I ec_h0) (ec70422_1646_1_1331 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1337 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_351 (ec70422_1646_1_1156 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_351 (ec70422_1646_1_380 n) (ec70422_1646_1_1156 n K I ec_h0) (ec70422_1646_1_1327 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1340 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_217 (ec70422_1646_1_897 K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_217 (ec70422_1646_1_391 n) (ec70422_1646_1_897 K I ec_h0) (ec70422_1646_1_1336 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1341 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_275 (ec70422_1646_1_1031 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_275 (ec70422_1646_1_340 n) (ec70422_1646_1_1031 n K I ec_h0) (ec70422_1646_1_1334 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1342 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_345 (ec70422_1646_1_1131 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_345 (ec70422_1646_1_795 n K) (ec70422_1646_1_1131 n K) (ec70422_1646_1_1333 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1343 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_330 (ec70422_1646_1_1146 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_330 (ec70422_1646_1_340 n) (ec70422_1646_1_1146 n K I ec_h0) (ec70422_1646_1_1337 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1344 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (ec70422_1646_1_340 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 ec70422_1646_1_330) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_330 (ec70422_1646_1_340 n) (ec70422_1646_1_1146 n K I ec_h0) (ec70422_1646_1_1337 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1346 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_188 (ec70422_1646_1_846 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_188 (ec70422_1646_1_141 I ec_h0) (ec70422_1646_1_846 K) (ec70422_1646_1_1340 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1347 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_216 (ec70422_1646_1_932 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_216 (ec70422_1646_1_391 n) (ec70422_1646_1_932 n K I ec_h0) (ec70422_1646_1_1341 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1348 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1646_1_375 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_371 n) ec70422_1646_1_402) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_423 ec70422_1646_1_830) Bool.false :=
  fun (n : Real) ↦ ec70422_1646_1_1117 n (ec70422_1646_1_375 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_371 n) ec70422_1646_1_402) ec70422_1646_1_423 ec70422_1646_1_830 (ec70422_1646_1_1108 n ec70422_1646_1_56 (ec70422_1646_1_375 n) ec70422_1646_1_567 (ec70422_1646_1_1305 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1111 n) (ec70422_1646_1_371 n) ec70422_1646_1_402 ec70422_1646_1_539 ec70422_1646_1_415 (ec70422_1646_1_1109 n ec70422_1646_1_315 (ec70422_1646_1_371 n) (ec70422_1646_1_1044 n) (ec70422_1646_1_1277 n)) (ec70422_1646_1_1142 n (nat_lit 1) (ec70422_1646_1_1312 n)))

omit [Fintype I] in
theorem ec70422_1646_1_1349 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_338 (ec70422_1646_1_1103 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_338 (ec70422_1646_1_344 n) (ec70422_1646_1_1103 n K) (ec70422_1646_1_1342 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1350 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_119 (ec70422_1646_1_529 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_119 ec70422_1646_1_388 (ec70422_1646_1_529 K) (ec70422_1646_1_1346 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1352 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_317 (ec70422_1646_1_1128 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_317 (ec70422_1646_1_391 n) (ec70422_1646_1_1128 n K I ec_h0) (ec70422_1646_1_1343 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1353 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_192 (ec70422_1646_1_706 K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_192 (ec70422_1646_1_496 n) (ec70422_1646_1_706 K I ec_h0) (ec70422_1646_1_1347 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1354 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_62 (ec70422_1646_1_358 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_62 ec70422_1646_1_133 (ec70422_1646_1_358 K) (ec70422_1646_1_1350 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1355 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_305 (ec70422_1646_1_1084 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_305 (ec70422_1646_1_380 n) (ec70422_1646_1_1084 n K) (ec70422_1646_1_1349 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1356 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_105 (ec70422_1646_1_530 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_105 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_530 K) (ec70422_1646_1_1353 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1358 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) ec70422_1646_1_34 ec70422_1646_1_206 :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1189 n K I ec_h0 ec70422_1646_1_34 (ec70422_1646_1_23 K) ec70422_1646_1_206 (ec70422_1646_1_1354 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1359 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_282 (ec70422_1646_1_1087 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_282 (ec70422_1646_1_695 n K) (ec70422_1646_1_1087 n K I ec_h0) (ec70422_1646_1_1352 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1360 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_78 (ec70422_1646_1_364 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_78 ec70422_1646_1_133 (ec70422_1646_1_364 K) (ec70422_1646_1_1356 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1361 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) ec70422_1646_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_440 (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1191 n K I ec_h0 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7737123400859219351784652800)) (ec70422_1646_1_1358 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1362 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (ec70422_1646_1_340 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 ec70422_1646_1_273) :=
  fun (n K : Real) ↦ ec70422_1646_1_1248 n K ec70422_1646_1_273 (ec70422_1646_1_340 n) (ec70422_1646_1_1043 n K) (ec70422_1646_1_1355 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1363 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_273 (ec70422_1646_1_1043 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_273 (ec70422_1646_1_340 n) (ec70422_1646_1_1043 n K) (ec70422_1646_1_1355 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1365 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_212 (ec70422_1646_1_1038 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_212 (ec70422_1646_1_519 n) (ec70422_1646_1_1038 n K I ec_h0) (ec70422_1646_1_1359 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1366 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) ec70422_1646_1_24 ec70422_1646_1_255 :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1217 n K I ec_h0 ec70422_1646_1_24 (ec70422_1646_1_23 K) ec70422_1646_1_255 (ec70422_1646_1_1360 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1367 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_250 (ec70422_1646_1_988 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_250 (ec70422_1646_1_391 n) (ec70422_1646_1_988 n K) (ec70422_1646_1_1363 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1368 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_845 ec70422_1646_1_986) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_845 ec70422_1646_1_986 Bool.false Bool.false (ec70422_1646_1_1115 n ec70422_1646_1_833 Bool.false (nat_lit 89599) (ec70422_1646_1_1116 n ec70422_1646_1_43 ec70422_1646_1_390 ec70422_1646_1_479 ec70422_1646_1_460 (ec70422_1646_1_1108 n ec70422_1646_1_232 ec70422_1646_1_43 (ec70422_1646_1_987 n) (ec70422_1646_1_1297 n)) (ec70422_1646_1_1109 n ec70422_1646_1_179 ec70422_1646_1_390 (ec70422_1646_1_875 n) (ec70422_1646_1_1301 n)) ec70422_1646_1_432)) (ec70422_1646_1_1115 n ec70422_1646_1_981 Bool.false (nat_lit 89599) (ec70422_1646_1_1116 n ec70422_1646_1_228 ec70422_1646_1_43 ec70422_1646_1_866 ec70422_1646_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1646_1_1111 n) ec70422_1646_1_96 ec70422_1646_1_44 ec70422_1646_1_550 ec70422_1646_1_580 (ec70422_1646_1_1112 n ec70422_1646_1_46 ec70422_1646_1_504 (nat_lit 1) (ec70422_1646_1_1108 n ec70422_1646_1_283 ec70422_1646_1_46 (ec70422_1646_1_1029 n) (ec70422_1646_1_1287 n))) (ec70422_1646_1_1108 n ec70422_1646_1_332 ec70422_1646_1_44 (ec70422_1646_1_1088 n) (ec70422_1646_1_1110 n))) (ec70422_1646_1_1109 n ec70422_1646_1_232 ec70422_1646_1_43 (ec70422_1646_1_987 n) (ec70422_1646_1_1297 n)) ec70422_1646_1_260))

omit [Fintype I] in
theorem ec70422_1646_1_1369 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_794 (Nat.add ec70422_1646_1_236 ec70422_1646_1_307) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_794 ec70422_1646_1_136 ec70422_1646_1_93 ec70422_1646_1_236 ec70422_1646_1_307 (ec70422_1646_1_816 ec70422_1646_1_89 ec70422_1646_1_196 (nat_lit 1173) (ec70422_1646_1_792 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec70422_1646_1_1136)) (ec70422_1646_1_813 ec70422_1646_1_43 ec70422_1646_1_297 (nat_lit 512) (ec70422_1646_1_786 ec70422_1646_1_77 ec70422_1646_1_43 ec70422_1646_1_563 ec70422_1646_1_787)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 (Nat.add ec70422_1646_1_528 ec70422_1646_1_912) ec70422_1646_1_136 ec70422_1646_1_93 (Nat.mul (nat_lit 1173) ec70422_1646_1_237) (Nat.mul (nat_lit 512) ec70422_1646_1_301) (ec70422_1646_1_770 ec70422_1646_1_89 ec70422_1646_1_237 (nat_lit 1173) (ec70422_1646_1_748 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec70422_1646_1_1151)) (ec70422_1646_1_779 ec70422_1646_1_43 ec70422_1646_1_301 (nat_lit 512) (ec70422_1646_1_750 ec70422_1646_1_30 ec70422_1646_1_43 ec70422_1646_1_234 ec70422_1646_1_1125)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) (ec70422_1646_1_777 ec70422_1646_1_528 ec70422_1646_1_912 Bool.true Bool.true (ec70422_1646_1_775 ec70422_1646_1_483 Bool.true (nat_lit 12799) (ec70422_1646_1_780 ec70422_1646_1_128 ec70422_1646_1_80 ec70422_1646_1_300 ec70422_1646_1_327 (ec70422_1646_1_867 (nat_lit 69) ec70422_1646_1_1164) (ec70422_1646_1_770 ec70422_1646_1_46 ec70422_1646_1_306 (nat_lit 100) (ec70422_1646_1_748 ec70422_1646_1_53 ec70422_1646_1_46 ec70422_1646_1_374 ec70422_1646_1_1054)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 (Nat.add ec70422_1646_1_418 ec70422_1646_1_454) ec70422_1646_1_128 ec70422_1646_1_80 (Nat.mul (nat_lit 69) ec70422_1646_1_184) (Nat.mul (nat_lit 100) ec70422_1646_1_281) (ec70422_1646_1_811 ec70422_1646_1_89 ec70422_1646_1_184 (nat_lit 69) (ec70422_1646_1_801 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70422_1646_1_1135)) (ec70422_1646_1_815 ec70422_1646_1_46 ec70422_1646_1_281 (nat_lit 100) (ec70422_1646_1_781 ec70422_1646_1_70 ec70422_1646_1_46 ec70422_1646_1_566 ec70422_1646_1_789)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_798 ec70422_1646_1_418 ec70422_1646_1_454 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_798 ec70422_1646_1_128 ec70422_1646_1_409 ec70422_1646_1_226 ec70422_1646_1_270 (ec70422_1646_1_815 ec70422_1646_1_89 ec70422_1646_1_170 (nat_lit 69) (ec70422_1646_1_781 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70422_1646_1_1135)) (ec70422_1646_1_811 ec70422_1646_1_388 ec70422_1646_1_207 (nat_lit 100) (ec70422_1646_1_801 ec70422_1646_1_28 ec70422_1646_1_388 ec70422_1646_1_225 ec70422_1646_1_1069)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_798 ec70422_1646_1_425 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1646_1_798 ec70422_1646_1_388 ec70422_1646_1_46 ec70422_1646_1_210 ec70422_1646_1_272 (ec70422_1646_1_781 ec70422_1646_1_28 ec70422_1646_1_388 ec70422_1646_1_225 ec70422_1646_1_1069) (ec70422_1646_1_801 ec70422_1646_1_70 ec70422_1646_1_46 ec70422_1646_1_566 ec70422_1646_1_789) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec70422_1646_1_777 ec70422_1646_1_560 ec70422_1646_1_728 Bool.true Bool.false (ec70422_1646_1_775 ec70422_1646_1_513 Bool.true (nat_lit 99) (ec70422_1646_1_780 ec70422_1646_1_138 ec70422_1646_1_85 ec70422_1646_1_286 ec70422_1646_1_349 (ec70422_1646_1_867 (nat_lit 20493) ec70422_1646_1_1164) (ec70422_1646_1_770 ec70422_1646_1_44 ec70422_1646_1_335 (nat_lit 12800) (ec70422_1646_1_748 ec70422_1646_1_121 ec70422_1646_1_44 ec70422_1646_1_476 ec70422_1646_1_755)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 (Nat.add ec70422_1646_1_449 ec70422_1646_1_498) ec70422_1646_1_138 ec70422_1646_1_85 (Nat.mul (nat_lit 20493) ec70422_1646_1_182) (Nat.mul (nat_lit 12800) ec70422_1646_1_288) (ec70422_1646_1_809 ec70422_1646_1_89 ec70422_1646_1_182 (nat_lit 20493) (ec70422_1646_1_797 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70422_1646_1_1134)) (ec70422_1646_1_808 ec70422_1646_1_44 ec70422_1646_1_288 (nat_lit 12800) (ec70422_1646_1_800 ec70422_1646_1_54 ec70422_1646_1_44 ec70422_1646_1_569 ec70422_1646_1_791)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_804 ec70422_1646_1_449 ec70422_1646_1_498 Bool.true Bool.false (ec70422_1646_1_812 ec70422_1646_1_424 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_1646_1_804 ec70422_1646_1_128 ec70422_1646_1_409 ec70422_1646_1_248 ec70422_1646_1_274 (ec70422_1646_1_808 ec70422_1646_1_89 ec70422_1646_1_163 (nat_lit 69) (ec70422_1646_1_800 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70422_1646_1_1134)) (ec70422_1646_1_809 ec70422_1646_1_388 ec70422_1646_1_231 (nat_lit 100) (ec70422_1646_1_797 ec70422_1646_1_18 ec70422_1646_1_388 ec70422_1646_1_208 ec70422_1646_1_1066)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec70422_1646_1_812 ec70422_1646_1_463 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70422_1646_1_804 ec70422_1646_1_413 ec70422_1646_1_94 ec70422_1646_1_277 ec70422_1646_1_320 (ec70422_1646_1_808 ec70422_1646_1_388 ec70422_1646_1_241 (nat_lit 594) (ec70422_1646_1_800 ec70422_1646_1_18 ec70422_1646_1_388 ec70422_1646_1_208 ec70422_1646_1_1066)) (ec70422_1646_1_809 ec70422_1646_1_44 ec70422_1646_1_296 (nat_lit 256) (ec70422_1646_1_797 ec70422_1646_1_54 ec70422_1646_1_44 ec70422_1646_1_569 ec70422_1646_1_791)) ec70422_1646_1_262)))))) (ec70422_1646_1_775 ec70422_1646_1_699 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1646_1_757 ec70422_1646_1_228 ec70422_1646_1_43 ec70422_1646_1_540 ec70422_1646_1_287 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec70422_1646_1_757 ec70422_1646_1_96 ec70422_1646_1_44 ec70422_1646_1_328 ec70422_1646_1_329 (ec70422_1646_1_779 ec70422_1646_1_46 ec70422_1646_1_321 (nat_lit 1) (ec70422_1646_1_750 ec70422_1646_1_53 ec70422_1646_1_46 ec70422_1646_1_374 ec70422_1646_1_1054)) (ec70422_1646_1_750 ec70422_1646_1_121 ec70422_1646_1_44 ec70422_1646_1_476 ec70422_1646_1_755)) (ec70422_1646_1_748 ec70422_1646_1_30 ec70422_1646_1_43 ec70422_1646_1_234 ec70422_1646_1_1125) ec70422_1646_1_260)))))

omit [Fintype I] in
theorem ec70422_1646_1_1371 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (ec70422_1646_1_141 I ec_h0) (ec70422_1646_1_12 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_572 ec70422_1646_1_717) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1199 n K I ec_h0 (ec70422_1646_1_141 I ec_h0) (ec70422_1646_1_12 n) ec70422_1646_1_572 ec70422_1646_1_717 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_188 (ec70422_1646_1_141 I ec_h0) (ec70422_1646_1_846 K) (ec70422_1646_1_1340 n K I ec_h0)) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_407 (ec70422_1646_1_12 n) (ec70422_1646_1_1167 n K I ec_h0) (ec70422_1646_1_1296 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_794 ec70422_1646_1_447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_794 (Nat.add ec70422_1646_1_435 ec70422_1646_1_447) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_794 ec70422_1646_1_435 ec70422_1646_1_447 Bool.true Bool.false ec70422_1646_1_1369

omit [Fintype I] in
theorem ec70422_1646_1_1376 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_465) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1198 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_465 (ec70422_1646_1_1201 n K I ec_h0) (ec70422_1646_1_1361 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1377 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_465) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1376 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1646_1_1378 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)) ec70422_1646_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_446 (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1219 n K I ec_h0 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921888)) (ec70422_1646_1_1366 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1379 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_446 (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1215 n K I ec_h0 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700921888)) (ec70422_1646_1_1366 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1380 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (ec70422_1646_1_340 n) ec70422_1646_1_628 → @LT.lt.{0} Real Real.instLT ec70422_1646_1_129 (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_491 ec70422_1646_1_628) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1198 n K I ec_h0 ec70422_1646_1_129 (ec70422_1646_1_340 n) ec70422_1646_1_491 ec70422_1646_1_628 (ec70422_1646_1_1194 n K I ec_h0 ec70422_1646_1_89 ec70422_1646_1_456 (nat_lit 18446744073709551616) (ec70422_1646_1_1187 n K I ec_h0 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7737123400859219351784652800)) (ec70422_1646_1_1358 n K I ec_h0)))

omit [Fintype I] in
theorem ec70422_1646_1_1381 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real ec70422_1646_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_506) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1225 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_133 (nat_lit 0) ec70422_1646_1_506 (ec70422_1646_1_1221 n K I ec_h0) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_78 ec70422_1646_1_133 (ec70422_1646_1_364 K) (ec70422_1646_1_1356 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1382 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_506) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1381 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit [Fintype I] in
theorem ec70422_1646_1_1383 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (ec70422_1646_1_810 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 ec70422_1646_1_164) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_164 (ec70422_1646_1_810 n K I ec_h0) (ec70422_1646_1_844 K) (ec70422_1646_1_1365 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1384 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_810 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464 ec70422_1646_1_164) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_164 (ec70422_1646_1_810 n K I ec_h0) (ec70422_1646_1_844 K) (ec70422_1646_1_1365 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1385 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_164 (ec70422_1646_1_844 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_164 (ec70422_1646_1_810 n K I ec_h0) (ec70422_1646_1_844 K) (ec70422_1646_1_1365 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1386 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (ec70422_1646_1_380 n) ec70422_1646_1_707 → @LE.le.{0} Real Real.instLE (ec70422_1646_1_519 n) (ec70422_1646_1_380 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_626 ec70422_1646_1_707) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1269 n K I ec_h0 (ec70422_1646_1_519 n) (ec70422_1646_1_380 n) ec70422_1646_1_626 ec70422_1646_1_707 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_212 (ec70422_1646_1_519 n) (ec70422_1646_1_1038 n K I ec_h0) (ec70422_1646_1_1359 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1387 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) ec70422_1646_1_1102 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_1081 ec70422_1646_1_1102) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_1081 ec70422_1646_1_1102 Bool.false Bool.false (ec70422_1646_1_1368 n)

omit [Fintype I] in
theorem ec70422_1646_1_1388 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_807 ec70422_1646_1_856) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_807 ec70422_1646_1_856 Bool.false Bool.false (ec70422_1646_1_1115 n ec70422_1646_1_760 Bool.false (nat_lit 1599) (ec70422_1646_1_1116 n (ec70422_1646_1_76 n) (ec70422_1646_1_375 n) ec70422_1646_1_455 ec70422_1646_1_431 (ec70422_1646_1_1112 n (ec70422_1646_1_12 n) ec70422_1646_1_444 (nat_lit 64) (ec70422_1646_1_1108 n ec70422_1646_1_104 (ec70422_1646_1_12 n) (ec70422_1646_1_843 n) (ec70422_1646_1_1303 n))) (ec70422_1646_1_1109 n ec70422_1646_1_56 (ec70422_1646_1_375 n) ec70422_1646_1_567 (ec70422_1646_1_1305 n)) (ec70422_1646_1_263 n))) (ec70422_1646_1_1115 n ec70422_1646_1_850 Bool.false (nat_lit 1599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1111 n) (ec70422_1646_1_371 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1646_1_12 n)) ec70422_1646_1_553 ec70422_1646_1_458 (ec70422_1646_1_1108 n ec70422_1646_1_315 (ec70422_1646_1_371 n) (ec70422_1646_1_1044 n) (ec70422_1646_1_1277 n)) (ec70422_1646_1_1118 n (ec70422_1646_1_12 n) ec70422_1646_1_437 (nat_lit 8) (ec70422_1646_1_1306 n)) (ec70422_1646_1_29 n ec70422_1646_1_75 (@Eq.refl.{1} Bool Bool.true)).2.2.1))

omit [Fintype I] in
theorem ec70422_1646_1_1389 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (ec70422_1646_1_559 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 ec70422_1646_1_155) :=
  fun (n K : Real) ↦ ec70422_1646_1_1248 n K ec70422_1646_1_155 (ec70422_1646_1_559 n) (ec70422_1646_1_832 n K) (ec70422_1646_1_1367 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1390 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_155 (ec70422_1646_1_832 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_155 (ec70422_1646_1_559 n) (ec70422_1646_1_832 n K) (ec70422_1646_1_1367 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1391 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_559 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486 ec70422_1646_1_155) :=
  fun (n K : Real) ↦ ec70422_1646_1_1249 n K ec70422_1646_1_155 (ec70422_1646_1_559 n) (ec70422_1646_1_832 n K) (ec70422_1646_1_1367 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1393 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_732 ec70422_1646_1_492) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1195 n K I ec_h0 (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) ec70422_1646_1_732 ec70422_1646_1_492 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_419 (ec70422_1646_1_87 K) (ec70422_1646_1_1174 n K I ec_h0) (ec70422_1646_1_1188 n K I ec_h0)) (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_34 (ec70422_1646_1_23 K) ec70422_1646_1_206 (ec70422_1646_1_1354 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1394 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_732 ec70422_1646_1_492) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1393 n K I ec_h0 (ec70422_1646_1_41 K)

omit [Fintype I] in
theorem ec70422_1646_1_1395 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 1934280850214804836691476479)) ec70422_1646_1_494) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_494 Bool.true (nat_lit 1934280850214804836691476479) (ec70422_1646_1_1377 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_794 (Nat.add ec70422_1646_1_435 ec70422_1646_1_447) (Bool.or Bool.true Bool.false) :=
  ec70422_1646_1_1375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_794 ec70422_1646_1_416 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_1646_1_794 ec70422_1646_1_43 ec70422_1646_1_390 ec70422_1646_1_291 ec70422_1646_1_252 (ec70422_1646_1_792 ec70422_1646_1_77 ec70422_1646_1_43 ec70422_1646_1_563 ec70422_1646_1_787) (ec70422_1646_1_786 ec70422_1646_1_22 ec70422_1646_1_390 ec70422_1646_1_235 ec70422_1646_1_1067) ec70422_1646_1_432))

omit [Fintype I] in
theorem ec70422_1646_1_1401 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1646_1_89) (Nat.mul (nat_lit 1048576) ec70422_1646_1_467) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_89 ec70422_1646_1_467 (nat_lit 1048576) (ec70422_1646_1_1378 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1402 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70422_1646_1_89)) (Nat.mul (nat_lit 18446744073709551616) ec70422_1646_1_459) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1222 n K I ec_h0 ec70422_1646_1_89 ec70422_1646_1_459 (nat_lit 18446744073709551616) (ec70422_1646_1_1379 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1403 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 65535)) ec70422_1646_1_546) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_546 Bool.false (nat_lit 65535) (ec70422_1646_1_1382 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1404 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) ec70422_1646_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 ec70422_1646_1_125) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_125 ec70422_1646_1_388 (ec70422_1646_1_522 K) (ec70422_1646_1_1385 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1405 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464 ec70422_1646_1_125) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_125 ec70422_1646_1_388 (ec70422_1646_1_522 K) (ec70422_1646_1_1385 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1406 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_125 (ec70422_1646_1_522 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_125 ec70422_1646_1_388 (ec70422_1646_1_522 K) (ec70422_1646_1_1385 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1407 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 104857599)) ec70422_1646_1_905) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_905 Bool.false (nat_lit 104857599) (ec70422_1646_1_1394 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1408 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_590 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_526 ec70422_1646_1_590) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_526 ec70422_1646_1_590 Bool.true Bool.false (ec70422_1646_1_1395 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1409 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_695 n K) ec70422_1646_1_402) ec70422_1646_1_895 → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_810 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_695 n K) ec70422_1646_1_402) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_602 ec70422_1646_1_895) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1267 n K I ec_h0 (ec70422_1646_1_810 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_695 n K) ec70422_1646_1_402) ec70422_1646_1_602 ec70422_1646_1_895 (ec70422_1646_1_1384 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1410 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_120 (ec70422_1646_1_708 n K) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_120 (ec70422_1646_1_23 K) (ec70422_1646_1_708 n K) (ec70422_1646_1_1390 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1411 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_23 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486 ec70422_1646_1_120) :=
  fun (n K : Real) ↦ ec70422_1646_1_1249 n K ec70422_1646_1_120 (ec70422_1646_1_23 K) (ec70422_1646_1_708 n K) (ec70422_1646_1_1390 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1412 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (ec70422_1646_1_23 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 ec70422_1646_1_120) :=
  fun (n K : Real) ↦ ec70422_1646_1_1248 n K ec70422_1646_1_120 (ec70422_1646_1_23 K) (ec70422_1646_1_708 n K) (ec70422_1646_1_1390 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1418 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_467) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1227 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_467 (ec70422_1646_1_1221 n K I ec_h0) (ec70422_1646_1_1378 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1419 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_467) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1418 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1646_1_1423 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (ec70422_1646_1_340 n) ec70422_1646_1_618 → @LT.lt.{0} Real Real.instLT ec70422_1646_1_129 (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_493 ec70422_1646_1_618) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1227 n K I ec_h0 ec70422_1646_1_129 (ec70422_1646_1_340 n) ec70422_1646_1_493 ec70422_1646_1_618 (ec70422_1646_1_1402 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1424 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_899 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_591 ec70422_1646_1_899) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_591 ec70422_1646_1_899 Bool.false Bool.false (ec70422_1646_1_1403 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1425 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_519 n) (ec70422_1646_1_353 K)) (Nat.add ec70422_1646_1_739 ec70422_1646_1_749) :=
  fun (n K : Real) ↦ ec70422_1646_1_1252 n K (ec70422_1646_1_519 n) (ec70422_1646_1_353 K) ec70422_1646_1_739 ec70422_1646_1_749 (ec70422_1646_1_1248 n K ec70422_1646_1_379 (ec70422_1646_1_519 n) (ec70422_1646_1_1157 n K) (ec70422_1646_1_1326 n K)) (ec70422_1646_1_1248 n K ec70422_1646_1_406 (ec70422_1646_1_353 K) (ec70422_1646_1_1166 n K) (ec70422_1646_1_1318 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1426 :
    @LT.lt.{0} Real Real.instLT ec70422_1646_1_136 ec70422_1646_1_397 :=
  ec70422_1646_1_154 ec70422_1646_1_696 ec70422_1646_1_774 ec70422_1646_1_136 ec70422_1646_1_397 ec70422_1646_1_249 ec70422_1646_1_303 (ec70422_1646_1_813 ec70422_1646_1_89 ec70422_1646_1_177 (nat_lit 1173) (ec70422_1646_1_786 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec70422_1646_1_1136)) (ec70422_1646_1_816 ec70422_1646_1_390 ec70422_1646_1_251 (nat_lit 512) (ec70422_1646_1_792 ec70422_1646_1_22 ec70422_1646_1_390 ec70422_1646_1_235 ec70422_1646_1_1067)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec70422_1646_1_1399

omit [Fintype I] in
theorem ec70422_1646_1_1427 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_57 (ec70422_1646_1_360 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_57 ec70422_1646_1_133 (ec70422_1646_1_360 K) (ec70422_1646_1_1406 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1428 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) ec70422_1646_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 ec70422_1646_1_57) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_57 ec70422_1646_1_133 (ec70422_1646_1_360 K) (ec70422_1646_1_1406 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1429 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464 ec70422_1646_1_57) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_57 ec70422_1646_1_133 (ec70422_1646_1_360 K) (ec70422_1646_1_1406 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1430 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1646_1_388) (Nat.mul (nat_lit 1) ec70422_1646_1_570) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1266 n K I ec_h0 ec70422_1646_1_388 ec70422_1646_1_570 (nat_lit 1) (ec70422_1646_1_1404 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1431 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1646_1_388)) (Nat.mul (nat_lit 100) ec70422_1646_1_574) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1268 n K I ec_h0 ec70422_1646_1_388 ec70422_1646_1_574 (nat_lit 100) (ec70422_1646_1_1405 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1432 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_910 ec70422_1646_1_872) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_910 ec70422_1646_1_872 Bool.false Bool.false (ec70422_1646_1_1407 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1433 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_87 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486 ec70422_1646_1_49) :=
  fun (n K : Real) ↦ ec70422_1646_1_1249 n K ec70422_1646_1_49 (ec70422_1646_1_87 K) (ec70422_1646_1_557 n) (ec70422_1646_1_1410 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1434 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (ec70422_1646_1_87 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 ec70422_1646_1_49) :=
  fun (n K : Real) ↦ ec70422_1646_1_1248 n K ec70422_1646_1_49 (ec70422_1646_1_87 K) (ec70422_1646_1_557 n) (ec70422_1646_1_1410 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1435 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_49 (ec70422_1646_1_557 n) :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_49 (ec70422_1646_1_87 K) (ec70422_1646_1_557 n) (ec70422_1646_1_1410 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1441 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_734 ec70422_1646_1_490) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1223 n K I ec_h0 (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) ec70422_1646_1_734 ec70422_1646_1_490 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_426 (ec70422_1646_1_87 K) (ec70422_1646_1_1203 n K I ec_h0) (ec70422_1646_1_1218 n K I ec_h0)) (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_24 (ec70422_1646_1_23 K) ec70422_1646_1_255 (ec70422_1646_1_1360 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1442 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_734 ec70422_1646_1_490) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1441 n K I ec_h0 (ec70422_1646_1_41 K)

omit [Fintype I] in
theorem ec70422_1646_1_1443 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 1208925819614629173657599)) ec70422_1646_1_477) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_477 Bool.true (nat_lit 1208925819614629173657599) (ec70422_1646_1_1419 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1446 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_380 n) (ec70422_1646_1_344 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_709 ec70422_1646_1_722) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1273 n K I ec_h0 (ec70422_1646_1_380 n) (ec70422_1646_1_344 n) ec70422_1646_1_709 ec70422_1646_1_722 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_351 (ec70422_1646_1_380 n) (ec70422_1646_1_1156 n K I ec_h0) (ec70422_1646_1_1327 n K I ec_h0)) (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_392 (ec70422_1646_1_344 n) (ec70422_1646_1_1162 n K I ec_h0) (ec70422_1646_1_1320 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1447 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_709 ec70422_1646_1_722) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1446 n K I ec_h0 (ec70422_1646_1_367 n)

omit [Fintype I] in
theorem ec70422_1646_1_1448 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_853 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_679 ec70422_1646_1_967) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1223 n K I ec_h0 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_853 n K I ec_h0) ec70422_1646_1_679 ec70422_1646_1_967 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_359 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1144 n K I ec_h0) (ec70422_1646_1_1316 n K I ec_h0)) (ec70422_1646_1_1226 n K I ec_h0 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_353 K) ec70422_1646_1_700 ec70422_1646_1_714 (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_386 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1163 n K I ec_h0) (ec70422_1646_1_1307 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_412 (ec70422_1646_1_353 K) (ec70422_1646_1_1178 n K I ec_h0) (ec70422_1646_1_1298 n K I ec_h0)))

omit [Fintype I] in
theorem ec70422_1646_1_1450 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_776 n) (Nat.add ec70422_1646_1_236 ec70422_1646_1_307) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_776 n) ec70422_1646_1_136 ec70422_1646_1_397 ec70422_1646_1_236 ec70422_1646_1_307 (ec70422_1646_1_802 n ec70422_1646_1_89 ec70422_1646_1_196 (nat_lit 1173) (ec70422_1646_1_778 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec70422_1646_1_1120 n))) (ec70422_1646_1_788 n ec70422_1646_1_390 ec70422_1646_1_297 (nat_lit 512) (ec70422_1646_1_772 n ec70422_1646_1_77 ec70422_1646_1_390 (ec70422_1646_1_361 n) (ec70422_1646_1_767 n))) ec70422_1646_1_1426

omit [Fintype I] in
theorem ec70422_1646_1_1451 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) ec70422_1646_1_2 ec70422_1646_1_246 :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1264 n K I ec_h0 ec70422_1646_1_2 (ec70422_1646_1_23 K) ec70422_1646_1_246 (ec70422_1646_1_1427 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1452 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_23 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464 ec70422_1646_1_2) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_2 (ec70422_1646_1_23 K) ec70422_1646_1_246 (ec70422_1646_1_1427 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1453 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (ec70422_1646_1_23 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 ec70422_1646_1_2) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_2 (ec70422_1646_1_23 K) ec70422_1646_1_246 (ec70422_1646_1_1427 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1455 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_776 n) ec70422_1646_1_447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_776 n) (Nat.add ec70422_1646_1_435 ec70422_1646_1_447) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_776 n) ec70422_1646_1_435 ec70422_1646_1_447 Bool.true Bool.false (ec70422_1646_1_1450 n)

omit [Fintype I] in
theorem ec70422_1646_1_1456 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_150 ec70422_1646_1_510 → @LT.lt.{0} Real Real.instLT ec70422_1646_1_409 ec70422_1646_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_608 ec70422_1646_1_510) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1267 n K I ec_h0 ec70422_1646_1_409 ec70422_1646_1_150 ec70422_1646_1_608 ec70422_1646_1_510 (ec70422_1646_1_1431 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1460 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (ec70422_1646_1_859 n K I ec_h0) ec70422_1646_1_743 → @LT.lt.{0} Real Real.instLT ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_545 ec70422_1646_1_743) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1267 n K I ec_h0 ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) ec70422_1646_1_545 ec70422_1646_1_743 (ec70422_1646_1_1429 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1461 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_370 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486 ec70422_1646_1_19) :=
  fun (n K : Real) ↦ ec70422_1646_1_1249 n K ec70422_1646_1_19 (ec70422_1646_1_370 n) ec70422_1646_1_209 (ec70422_1646_1_1435 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1462 :
    ∀ (n K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K) ec70422_1646_1_19 ec70422_1646_1_209 :=
  fun (n K : Real) ↦ ec70422_1646_1_1247 n K ec70422_1646_1_19 (ec70422_1646_1_370 n) ec70422_1646_1_209 (ec70422_1646_1_1435 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1463 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (ec70422_1646_1_370 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 ec70422_1646_1_19) :=
  fun (n K : Real) ↦ ec70422_1646_1_1248 n K ec70422_1646_1_19 (ec70422_1646_1_370 n) ec70422_1646_1_209 (ec70422_1646_1_1435 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1464 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 65535)) ec70422_1646_1_906) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_906 Bool.false (nat_lit 65535) (ec70422_1646_1_1442 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1468 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_1022 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_525 ec70422_1646_1_1022) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_525 ec70422_1646_1_1022 Bool.true Bool.false (ec70422_1646_1_1443 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1470 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_970) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_970 Bool.false (nat_lit 99) (ec70422_1646_1_1447 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1471 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_464 (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1263 n K I ec_h0 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328400)) (ec70422_1646_1_1451 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1472 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) ec70422_1646_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_464 (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1265 n K I ec_h0 (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910328400)) (ec70422_1646_1_1451 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1473 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real ec70422_1646_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_549) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1270 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_133 (nat_lit 0) ec70422_1646_1_549 (ec70422_1646_1_1271 n K I ec_h0) (ec70422_1646_1_1428 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1474 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_549) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1473 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

omit [Fintype I] in
theorem ec70422_1646_1_1479 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) ec70422_1646_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_486 (nat_lit 1)) :=
  fun (n K : Real) ↦ ec70422_1646_1_1248 n K (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 77371031094407382818357248)) (ec70422_1646_1_1462 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1480 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 77371031094407382818357248) ec70422_1646_1_486 (ec70422_1646_1_1244 n K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1646_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_486 (nat_lit 1)) :=
  fun (n K : Real) ↦ ec70422_1646_1_1249 n K (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 77371031094407382818357248)) (ec70422_1646_1_1462 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1481 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_370 n))) ec70422_1646_1_534 :=
  fun (n K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec70422_1646_1_1245 n K) (ec70422_1646_1_370 n) ec70422_1646_1_534 (ec70422_1646_1_1463 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1482 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_391 n) (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_627 ec70422_1646_1_613) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1196 n K I ec_h0 (ec70422_1646_1_340 n) (ec70422_1646_1_391 n) ec70422_1646_1_627 ec70422_1646_1_613 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_278 (ec70422_1646_1_340 n) (ec70422_1646_1_1015 n K I ec_h0) (ec70422_1646_1_1331 n K I ec_h0)) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_217 (ec70422_1646_1_391 n) (ec70422_1646_1_897 K I ec_h0) (ec70422_1646_1_1336 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1485 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_627 ec70422_1646_1_613) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1482 n K I ec_h0 (ec70422_1646_1_365 n)

omit [Fintype I] in
theorem ec70422_1646_1_1486 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_1064 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_911 ec70422_1646_1_1064) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_911 ec70422_1646_1_1064 Bool.false Bool.true (ec70422_1646_1_1464 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1487 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_519 n) (ec70422_1646_1_576 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_752 ec70422_1646_1_623) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1270 n K I ec_h0 (ec70422_1646_1_576 n) (ec70422_1646_1_519 n) ec70422_1646_1_752 ec70422_1646_1_623 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_428 (ec70422_1646_1_576 n) (ec70422_1646_1_1208 n K I ec_h0) (ec70422_1646_1_1302 n K I ec_h0)) (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_212 (ec70422_1646_1_519 n) (ec70422_1646_1_1038 n K I ec_h0) (ec70422_1646_1_1359 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1488 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_752 ec70422_1646_1_623) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1487 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1646_1_496 n) (ec70422_1646_1_552 n) (ec70422_1646_1_411 n))

omit [Fintype I] in
theorem ec70422_1646_1_1489 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_946 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_977 ec70422_1646_1_946) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_977 ec70422_1646_1_946 Bool.false Bool.false (ec70422_1646_1_1470 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1490 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70422_1646_1_89)) (Nat.mul (nat_lit 18446744073709551616) ec70422_1646_1_480) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1268 n K I ec_h0 ec70422_1646_1_89 ec70422_1646_1_480 (nat_lit 18446744073709551616) (ec70422_1646_1_1471 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1491 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70422_1646_1_89) (Nat.mul (nat_lit 70) ec70422_1646_1_478) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1266 n K I ec_h0 ec70422_1646_1_89 ec70422_1646_1_478 (nat_lit 70) (ec70422_1646_1_1472 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1494 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_582) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_582 Bool.false (nat_lit 99) (ec70422_1646_1_1474 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1496 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec70422_1646_1_89) (Nat.mul (nat_lit 1048576) ec70422_1646_1_507) :=
  fun (n K : Real) ↦ ec70422_1646_1_1256 n K ec70422_1646_1_89 ec70422_1646_1_507 (nat_lit 1048576) (ec70422_1646_1_1479 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1497 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 104857599)) ec70422_1646_1_883) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_883 Bool.false (nat_lit 104857599) (ec70422_1646_1_1485 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1498 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (ec70422_1646_1_399 n) ec70422_1646_1_829 → @Eq.{1} Real (ec70422_1646_1_399 n) (ec70422_1646_1_387 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_534 ec70422_1646_1_829) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1259 n K (ec70422_1646_1_387 n) (ec70422_1646_1_399 n) ec70422_1646_1_534 ec70422_1646_1_829 (ec70422_1646_1_1481 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1505 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_958) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_958 Bool.false (nat_lit 99) (ec70422_1646_1_1488 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1506 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_517 ec70422_1646_1_646) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1198 n K I ec_h0 ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) ec70422_1646_1_517 ec70422_1646_1_646 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_62 ec70422_1646_1_133 (ec70422_1646_1_358 K) (ec70422_1646_1_1350 n K I ec_h0)) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_313 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1049 n K I ec_h0) (ec70422_1646_1_1325 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1507 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_478) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1267 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_478 (ec70422_1646_1_1271 n K I ec_h0) (ec70422_1646_1_1472 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1508 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add (nat_lit 0) ec70422_1646_1_478) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1507 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1646_1_1510 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_514 ec70422_1646_1_687) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1227 n K I ec_h0 ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) ec70422_1646_1_514 ec70422_1646_1_687 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_78 ec70422_1646_1_133 (ec70422_1646_1_364 K) (ec70422_1646_1_1356 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_359 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1144 n K I ec_h0) (ec70422_1646_1_1316 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1511 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (ec70422_1646_1_340 n) ec70422_1646_1_686 → @LT.lt.{0} Real Real.instLT ec70422_1646_1_129 (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_503 ec70422_1646_1_686) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1267 n K I ec_h0 ec70422_1646_1_129 (ec70422_1646_1_340 n) ec70422_1646_1_503 ec70422_1646_1_686 (ec70422_1646_1_1490 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1512 :
    ∀ (n K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add (nat_lit 0) ec70422_1646_1_507) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1251 n K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1245 n K)) (ec70422_1646_1_1479 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1513 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add (nat_lit 0) ec70422_1646_1_507) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1512 n K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1646_1_1514 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_869 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_617 ec70422_1646_1_869) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_617 ec70422_1646_1_869 Bool.false Bool.true (ec70422_1646_1_1494 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1516 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_984 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_902 ec70422_1646_1_984) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_902 ec70422_1646_1_984 Bool.false Bool.false (ec70422_1646_1_1497 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1517 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_496 n) (ec70422_1646_1_552 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_575 ec70422_1646_1_643) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1223 n K I ec_h0 (ec70422_1646_1_496 n) (ec70422_1646_1_552 n) ec70422_1646_1_575 ec70422_1646_1_643 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_192 (ec70422_1646_1_496 n) (ec70422_1646_1_706 K I ec_h0) (ec70422_1646_1_1347 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_311 (ec70422_1646_1_552 n) (ec70422_1646_1_1065 n K I ec_h0) (ec70422_1646_1_1328 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1518 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_575 ec70422_1646_1_643) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1517 n K I ec_h0 (ec70422_1646_1_411 n)

omit [Fintype I] in
theorem ec70422_1646_1_1520 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_391 n) (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_621 ec70422_1646_1_605) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1225 n K I ec_h0 (ec70422_1646_1_340 n) (ec70422_1646_1_391 n) ec70422_1646_1_621 ec70422_1646_1_605 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_275 (ec70422_1646_1_340 n) (ec70422_1646_1_1031 n K I ec_h0) (ec70422_1646_1_1334 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_216 (ec70422_1646_1_391 n) (ec70422_1646_1_932 n K I ec_h0) (ec70422_1646_1_1341 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1523 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_621 ec70422_1646_1_605) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1520 n K I ec_h0 (ec70422_1646_1_365 n)

omit [Fintype I] in
theorem ec70422_1646_1_1526 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_784 ec70422_1646_1_509) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1273 n K I ec_h0 (ec70422_1646_1_87 K) (ec70422_1646_1_42 K) ec70422_1646_1_784 ec70422_1646_1_509 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_439 (ec70422_1646_1_87 K) (ec70422_1646_1_1243 n K I ec_h0) (ec70422_1646_1_1262 n K I ec_h0)) (ec70422_1646_1_1452 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1527 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_784 ec70422_1646_1_509) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1526 n K I ec_h0 (ec70422_1646_1_41 K)

omit [Fintype I] in
theorem ec70422_1646_1_1528 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 922337203685477580729)) ec70422_1646_1_515) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_515 Bool.true (nat_lit 922337203685477580729) (ec70422_1646_1_1508 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1529 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910328400) ec70422_1646_1_464 (Nat.add (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec70422_1646_1_721) ec70422_1646_1_686)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) s → @LE.le.{0} Real Real.instLE (ec70422_1646_1_340 n) (ec70422_1646_1_369 n) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0) (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) (ec70422_1646_1_340 n) (ec70422_1646_1_369 n) ec70422_1646_1_686 (Nat.mul (nat_lit 2) ec70422_1646_1_721) (ec70422_1646_1_1344 n K I ec_h0) (ec70422_1646_1_1268 n K I ec_h0 (ec70422_1646_1_344 n) ec70422_1646_1_721 (nat_lit 2) (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_392 (ec70422_1646_1_344 n) (ec70422_1646_1_1162 n K I ec_h0) (ec70422_1646_1_1320 n K I ec_h0)))

omit [Fintype I] in
theorem ec70422_1646_1_1530 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3689348814741910328400) ec70422_1646_1_464 (Nat.add (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (Nat.mul (nat_lit 2) ec70422_1646_1_721) ec70422_1646_1_686)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) s → @LE.le.{0} Real Real.instLE (ec70422_1646_1_340 n) (ec70422_1646_1_369 n) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1529 n K I ec_h0 (nat_lit 49)

omit [Fintype I] in
theorem ec70422_1646_1_1531 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) s → @LE.le.{0} Real Real.instLE (ec70422_1646_1_340 n) (ec70422_1646_1_369 n) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1530 n K I ec_h0 (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1646_1_1532 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910328400) ec70422_1646_1_464 (ec70422_1646_1_1250 n K I ec_h0)) (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) Bool.true → @LE.le.{0} Real Real.instLE (ec70422_1646_1_340 n) (ec70422_1646_1_369 n) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1531 n K I ec_h0 Bool.true

omit [Fintype I] in
theorem ec70422_1646_1_1534 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.mul (Nat.succ (nat_lit 19342757773601845663498239)) ec70422_1646_1_551) Bool.true :=
  fun (n K : Real) ↦ ec70422_1646_1_1257 n K ec70422_1646_1_551 Bool.true (nat_lit 19342757773601845663498239) (ec70422_1646_1_1513 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1537 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_137 I ec_h0) (ec70422_1646_1_666 n I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_588 ec70422_1646_1_665) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1227 n K I ec_h0 (ec70422_1646_1_137 I ec_h0) (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_588 ec70422_1646_1_665 (ec70422_1646_1_1222 n K I ec_h0 (ec70422_1646_1_81 I ec_h0) ec70422_1646_1_538 (nat_lit 2) (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_105 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_530 K) (ec70422_1646_1_1353 n K I ec_h0))) (ec70422_1646_1_1329 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1539 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_695 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_87 K) (ec70422_1646_1_576 n)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_645 ec70422_1646_1_1010) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1273 n K I ec_h0 (ec70422_1646_1_695 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_87 K) (ec70422_1646_1_576 n)) ec70422_1646_1_645 ec70422_1646_1_1010 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_282 (ec70422_1646_1_695 n K) (ec70422_1646_1_1087 n K I ec_h0) (ec70422_1646_1_1352 n K I ec_h0)) (ec70422_1646_1_1274 n K I ec_h0 (ec70422_1646_1_87 K) (ec70422_1646_1_576 n) ec70422_1646_1_783 ec70422_1646_1_758 (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_439 (ec70422_1646_1_87 K) (ec70422_1646_1_1243 n K I ec_h0) (ec70422_1646_1_1262 n K I ec_h0)) (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_428 (ec70422_1646_1_576 n) (ec70422_1646_1_1208 n K I ec_h0) (ec70422_1646_1_1302 n K I ec_h0)))

omit [Fintype I] in
theorem ec70422_1646_1_1540 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_810 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_740 ec70422_1646_1_604) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1273 n K I ec_h0 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_810 n K I ec_h0) ec70422_1646_1_740 ec70422_1646_1_604 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_405 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1171 n K I ec_h0) (ec70422_1646_1_1314 n K I ec_h0)) (ec70422_1646_1_1383 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1541 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 1)) ec70422_1646_1_887) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_887 Bool.false (nat_lit 1) (ec70422_1646_1_1518 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1542 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 65535)) ec70422_1646_1_888) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_888 Bool.false (nat_lit 65535) (ec70422_1646_1_1523 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1544 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_853 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_649 ec70422_1646_1_936) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1195 n K I ec_h0 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_853 n K I ec_h0) ec70422_1646_1_649 ec70422_1646_1_936 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_313 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1049 n K I ec_h0) (ec70422_1646_1_1325 n K I ec_h0)) (ec70422_1646_1_1202 n K I ec_h0 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_353 K) ec70422_1646_1_661 ec70422_1646_1_692 (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_336 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1126 n K I ec_h0) (ec70422_1646_1_1319 n K I ec_h0)) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_352 (ec70422_1646_1_353 K) (ec70422_1646_1_1150 n K I ec_h0) (ec70422_1646_1_1315 n K I ec_h0)))

omit [Fintype I] in
theorem ec70422_1646_1_1545 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_921) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_921 Bool.false (nat_lit 99) (ec70422_1646_1_1527 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1546 :
    ∀ (n K : Real), @Eq.{1} Real (ec70422_1646_1_399 n) (ec70422_1646_1_387 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_534 ec70422_1646_1_829) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1498 n K (ec70422_1646_1_1248 n K ec70422_1646_1_462 (ec70422_1646_1_399 n) (ec70422_1646_1_1210 n K) (ec70422_1646_1_1246 n K))

omit [Fintype I] in
theorem ec70422_1646_1_1547 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add ec70422_1646_1_534 ec70422_1646_1_829) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1546 n K (ec70422_1646_1_377 n)

omit [Fintype I] in
theorem ec70422_1646_1_1549 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_1012 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_558 ec70422_1646_1_1012) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_558 ec70422_1646_1_1012 Bool.true Bool.true (ec70422_1646_1_1528 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1551 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_391 n) (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_688 ec70422_1646_1_664) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1270 n K I ec_h0 (ec70422_1646_1_340 n) (ec70422_1646_1_391 n) ec70422_1646_1_688 ec70422_1646_1_664 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_330 (ec70422_1646_1_340 n) (ec70422_1646_1_1146 n K I ec_h0) (ec70422_1646_1_1337 n K I ec_h0)) (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_317 (ec70422_1646_1_391 n) (ec70422_1646_1_1128 n K I ec_h0) (ec70422_1646_1_1343 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1552 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_688 ec70422_1646_1_664) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1551 n K I ec_h0 (ec70422_1646_1_365 n)

omit [Fintype I] in
theorem ec70422_1646_1_1556 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_610 ec70422_1646_1_484) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1199 n K I ec_h0 (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) ec70422_1646_1_610 ec70422_1646_1_484 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_217 (ec70422_1646_1_391 n) (ec70422_1646_1_897 K I ec_h0) (ec70422_1646_1_1336 n K I ec_h0)) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_34 (ec70422_1646_1_23 K) ec70422_1646_1_206 (ec70422_1646_1_1354 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1557 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_610 ec70422_1646_1_484) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1556 n K I ec_h0 (ec70422_1646_1_638 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1558 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_141 I ec_h0) ec70422_1646_1_402) (Nat.add ec70422_1646_1_573 ec70422_1646_1_583) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1202 n K I ec_h0 (ec70422_1646_1_141 I ec_h0) ec70422_1646_1_402 ec70422_1646_1_573 ec70422_1646_1_583 (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_188 (ec70422_1646_1_141 I ec_h0) (ec70422_1646_1_846 K) (ec70422_1646_1_1340 n K I ec_h0)) (ec70422_1646_1_1193 n K I ec_h0 ec70422_1646_1_388 ec70422_1646_1_536 (nat_lit 1) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_119 ec70422_1646_1_388 (ec70422_1646_1_529 K) (ec70422_1646_1_1346 n K I ec_h0)))

omit [Fintype I] in
theorem ec70422_1646_1_1560 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_1121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_900 ec70422_1646_1_1121) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_900 ec70422_1646_1_1121 Bool.false Bool.false (ec70422_1646_1_1541 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1561 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1190 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_340 n) ec70422_1646_1_140) (Nat.add ec70422_1646_1_628 ec70422_1646_1_495) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1202 n K I ec_h0 (ec70422_1646_1_340 n) ec70422_1646_1_140 ec70422_1646_1_628 ec70422_1646_1_495 (ec70422_1646_1_1335 n K I ec_h0) (ec70422_1646_1_1211 n K I ec_h0 (nat_lit 1048576) (ec70422_1646_1_1361 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1562 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_129 (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_491 ec70422_1646_1_628) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1380 n K I ec_h0 (ec70422_1646_1_1335 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1563 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.mul (Nat.succ (nat_lit 2097151)) ec70422_1646_1_955) Bool.false :=
  fun (n K : Real) ↦ ec70422_1646_1_1257 n K ec70422_1646_1_955 Bool.false (nat_lit 2097151) (ec70422_1646_1_1547 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1564 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 104857599)) ec70422_1646_1_860) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_860 Bool.false (nat_lit 104857599) (ec70422_1646_1_1557 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1565 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_942) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_942 Bool.false (nat_lit 99) (ec70422_1646_1_1552 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1566 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (ec70422_1646_1_519 n) (ec70422_1646_1_380 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_626 ec70422_1646_1_707) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1386 n K I ec_h0 (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_351 (ec70422_1646_1_380 n) (ec70422_1646_1_1156 n K I ec_h0) (ec70422_1646_1_1327 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1569 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_133 (ec70422_1646_1_859 n K I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_545 ec70422_1646_1_743) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1460 n K I ec_h0 (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_405 (ec70422_1646_1_859 n K I ec_h0) (ec70422_1646_1_1171 n K I ec_h0) (ec70422_1646_1_1314 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1570 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_626 ec70422_1646_1_707) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1566 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec70422_1646_1_496 n) (ec70422_1646_1_348 n) (ec70422_1646_1_7 n hn) (ec70422_1646_1_475 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_344 n) (ec70422_1646_1_380 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec70422_1646_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70422_1646_1_380 n) (ec70422_1646_1_344 n) (ec70422_1646_1_367 n))))

omit [Fintype I] in
theorem ec70422_1646_1_1574 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_140) (Nat.add ec70422_1646_1_665 ec70422_1646_1_488) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1226 n K I ec_h0 (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_140 ec70422_1646_1_665 ec70422_1646_1_488 (ec70422_1646_1_1329 n K I ec_h0) (ec70422_1646_1_1401 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1577 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_740 ec70422_1646_1_604) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1540 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1646_1_854 n K I ec_h0) (ec70422_1646_1_773 n K I ec_h0) (ec70422_1646_1_1294 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1580 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1216 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0)) (Nat.add ec70422_1646_1_586 ec70422_1646_1_542) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1226 n K I ec_h0 (ec70422_1646_1_496 n) (ec70422_1646_1_81 I ec_h0) ec70422_1646_1_586 ec70422_1646_1_542 (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_192 (ec70422_1646_1_496 n) (ec70422_1646_1_706 K I ec_h0) (ec70422_1646_1_1347 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_105 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_530 K) (ec70422_1646_1_1353 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1582 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_952 ec70422_1646_1_964) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_952 ec70422_1646_1_964 Bool.false Bool.false (ec70422_1646_1_1565 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1583 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_922) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_922 Bool.false (nat_lit 99) (ec70422_1646_1_1570 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1588 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_943) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_943 Bool.false (nat_lit 99) (ec70422_1646_1_1577 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1591 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_599 ec70422_1646_1_482) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1216 n K I ec_h0) (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) ec70422_1646_1_599 ec70422_1646_1_482 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_216 (ec70422_1646_1_391 n) (ec70422_1646_1_932 n K I ec_h0) (ec70422_1646_1_1341 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_24 (ec70422_1646_1_23 K) ec70422_1646_1_255 (ec70422_1646_1_1360 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1592 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_599 ec70422_1646_1_482) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1591 n K I ec_h0 (ec70422_1646_1_638 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1593 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1646_1_685 n I ec_h0)) (ec70422_1646_1_450 ec70422_1646_1_336) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (Nat.add (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) (Nat.mul (Nat.succ n_1) (Nat.add (ec70422_1646_1_450 ec70422_1646_1_336) (Nat.add ec70422_1646_1_573 ec70422_1646_1_583))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) Bool.true → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_501 I ec_h0) (ec70422_1646_1_685 n I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0) (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) (ec70422_1646_1_501 I ec_h0) (ec70422_1646_1_685 n I ec_h0) (Nat.add ec70422_1646_1_573 ec70422_1646_1_583) (ec70422_1646_1_450 ec70422_1646_1_336) (ec70422_1646_1_1558 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1594 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_727 ec70422_1646_1_1033) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_727 ec70422_1646_1_1033 Bool.true Bool.false (ec70422_1646_1_1115 n ec70422_1646_1_710 Bool.true (nat_lit 2958) (ec70422_1646_1_1113 n ec70422_1646_1_128 ec70422_1646_1_409 ec70422_1646_1_403 ec70422_1646_1_429 (ec70422_1646_1_1112 n ec70422_1646_1_89 ec70422_1646_1_381 (nat_lit 69) (ec70422_1646_1_1108 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3862684)) (ec70422_1646_1_1313 n))) (ec70422_1646_1_1142 n (nat_lit 100) (ec70422_1646_1_1312 n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec70422_1646_1_1388 n)

omit [Fintype I] in
theorem ec70422_1646_1_1595 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_129 (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_493 ec70422_1646_1_618) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1423 n K I ec_h0 (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_275 (ec70422_1646_1_340 n) (ec70422_1646_1_1031 n K I ec_h0) (ec70422_1646_1_1334 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1600 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 65535)) ec70422_1646_1_861) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_861 Bool.false (nat_lit 65535) (ec70422_1646_1_1592 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1602 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_1082 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_950 ec70422_1646_1_1082) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_950 ec70422_1646_1_1082 Bool.false Bool.true (ec70422_1646_1_1588 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1603 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_409 ec70422_1646_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_585 ec70422_1646_1_489) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1198 n K I ec_h0 ec70422_1646_1_409 ec70422_1646_1_150 ec70422_1646_1_585 ec70422_1646_1_489 (ec70422_1646_1_1194 n K I ec_h0 ec70422_1646_1_388 ec70422_1646_1_547 (nat_lit 100) (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_119 ec70422_1646_1_388 (ec70422_1646_1_529 K) (ec70422_1646_1_1346 n K I ec_h0))) (ec70422_1646_1_1211 n K I ec_h0 (nat_lit 70) (ec70422_1646_1_1361 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1604 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_585 ec70422_1646_1_489) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1603 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit [Fintype I] in
theorem ec70422_1646_1_1609 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 1048575)) ec70422_1646_1_857) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_857 Bool.true (nat_lit 1048575) (ec70422_1646_1_1604 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1610 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_898 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_871 ec70422_1646_1_898) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_871 ec70422_1646_1_898 Bool.false Bool.true (ec70422_1646_1_1600 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1616 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_1091 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_862 ec70422_1646_1_1091) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_862 ec70422_1646_1_1091 Bool.true Bool.false (ec70422_1646_1_1609 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1627 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_394 n) (ec70422_1646_1_445 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_725 ec70422_1646_1_864) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1198 n K I ec_h0 (ec70422_1646_1_394 n) (ec70422_1646_1_445 n) ec70422_1646_1_725 ec70422_1646_1_864 (ec70422_1646_1_1194 n K I ec_h0 (ec70422_1646_1_375 n) ec70422_1646_1_697 (nat_lit 65536) (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_389 (ec70422_1646_1_375 n) (ec70422_1646_1_1159 n K I ec_h0) (ec70422_1646_1_1304 n K I ec_h0))) (ec70422_1646_1_1561 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1628 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_725 ec70422_1646_1_864) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1627 n K I ec_h0 (ec70422_1646_1_474 n)

omit [Fintype I] in
theorem ec70422_1646_1_1630 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_526 ec70422_1646_1_590) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1408 n K I ec_h0 (ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_531 Bool.false (nat_lit 104857599) (ec70422_1646_1_1196 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_133 (nat_lit 0) ec70422_1646_1_518 (ec70422_1646_1_1201 n K I ec_h0) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_62 ec70422_1646_1_133 (ec70422_1646_1_358 K) (ec70422_1646_1_1350 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))

omit [Fintype I] in
theorem ec70422_1646_1_1631 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_673 ec70422_1646_1_516) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1269 n K I ec_h0 (ec70422_1646_1_391 n) (ec70422_1646_1_23 K) ec70422_1646_1_673 ec70422_1646_1_516 (ec70422_1646_1_1263 n K I ec_h0 ec70422_1646_1_317 (ec70422_1646_1_391 n) (ec70422_1646_1_1128 n K I ec_h0) (ec70422_1646_1_1343 n K I ec_h0)) (ec70422_1646_1_1453 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1632 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_673 ec70422_1646_1_516) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1631 n K I ec_h0 (ec70422_1646_1_638 n K hK)

omit [Fintype I] in
theorem ec70422_1646_1_1637 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 24)) ec70422_1646_1_1030) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_1030 Bool.true (nat_lit 24) (ec70422_1646_1_1628 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1638 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1261 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_695 n K) ec70422_1646_1_402) (Nat.add ec70422_1646_1_648 ec70422_1646_1_598) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1274 n K I ec_h0 (ec70422_1646_1_695 n K) ec70422_1646_1_402 ec70422_1646_1_648 ec70422_1646_1_598 (ec70422_1646_1_1265 n K I ec_h0 ec70422_1646_1_282 (ec70422_1646_1_695 n K) (ec70422_1646_1_1087 n K I ec_h0) (ec70422_1646_1_1352 n K I ec_h0)) (ec70422_1646_1_1430 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1641 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_129 (ec70422_1646_1_340 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_503 ec70422_1646_1_686) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1511 n K I ec_h0 (ec70422_1646_1_1344 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1642 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_902 ec70422_1646_1_984) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1516 n K I ec_h0 (ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_976 Bool.false (nat_lit 1638399) (ec70422_1646_1_1196 n K I ec_h0 (ec70422_1646_1_76 n) (ec70422_1646_1_375 n) ec70422_1646_1_733 ec70422_1646_1_701 (ec70422_1646_1_1194 n K I ec_h0 (ec70422_1646_1_12 n) ec70422_1646_1_718 (nat_lit 64) (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_407 (ec70422_1646_1_12 n) (ec70422_1646_1_1167 n K I ec_h0) (ec70422_1646_1_1296 n K I ec_h0))) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_389 (ec70422_1646_1_375 n) (ec70422_1646_1_1159 n K I ec_h0) (ec70422_1646_1_1304 n K I ec_h0)) (ec70422_1646_1_263 n)))

omit [Fintype I] in
theorem ec70422_1646_1_1645 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1646_1_685 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_140) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_723 ec70422_1646_1_876) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1227 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_1646_1_685 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_666 n I ec_h0) ec70422_1646_1_140) ec70422_1646_1_723 ec70422_1646_1_876 (ec70422_1646_1_1222 n K I ec_h0 (ec70422_1646_1_685 n I ec_h0) ec70422_1646_1_704 (nat_lit 65536) (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_386 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1163 n K I ec_h0) (ec70422_1646_1_1307 n K I ec_h0))) (ec70422_1646_1_1574 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1646 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 99)) ec70422_1646_1_880) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_880 Bool.false (nat_lit 99) (ec70422_1646_1_1632 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1650 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_868 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_1036 ec70422_1646_1_868) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_1036 ec70422_1646_1_868 Bool.true Bool.true (ec70422_1646_1_1637 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1653 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (Nat.add (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) (Nat.mul (Nat.succ n_1) (Nat.add (ec70422_1646_1_450 ec70422_1646_1_336) (Nat.add ec70422_1646_1_573 ec70422_1646_1_583))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) Bool.true → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_501 I ec_h0) (ec70422_1646_1_685 n I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1593 n K I ec_h0 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_336 (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_1126 n K I ec_h0) (ec70422_1646_1_1319 n K I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1654 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (Nat.add (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) (Nat.mul (Nat.succ (nat_lit 104857599)) (Nat.add (ec70422_1646_1_450 ec70422_1646_1_336) (Nat.add ec70422_1646_1_573 ec70422_1646_1_583))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) Bool.true → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_501 I ec_h0) (ec70422_1646_1_685 n I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1653 n K I ec_h0 (nat_lit 104857599)

omit [Fintype I] in
theorem ec70422_1646_1_1655 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7737123400859219351784652800) ec70422_1646_1_440 (ec70422_1646_1_1181 n K I ec_h0)) (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) Bool.true → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_501 I ec_h0) (ec70422_1646_1_685 n I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1654 n K I ec_h0 (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1646_1_1657 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_930 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_892 ec70422_1646_1_930) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_892 ec70422_1646_1_930 Bool.false Bool.true (ec70422_1646_1_1646 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1659 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_607 n I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_663 ec70422_1646_1_870) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1223 n K I ec_h0 (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_607 n I ec_h0) ec70422_1646_1_663 ec70422_1646_1_870 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_326 (ec70422_1646_1_666 n I ec_h0) (ec70422_1646_1_1101 n K I ec_h0) (ec70422_1646_1_1321 n K I ec_h0)) (ec70422_1646_1_1580 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1660 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_663 ec70422_1646_1_870) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1659 n K I ec_h0 (ec70422_1646_1_603 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1664 :
    ∀ (n K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1245 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_340 n) ec70422_1646_1_140) (Nat.add ec70422_1646_1_672 ec70422_1646_1_548) :=
  fun (n K : Real) ↦ ec70422_1646_1_1252 n K (ec70422_1646_1_340 n) ec70422_1646_1_140 ec70422_1646_1_672 ec70422_1646_1_548 (ec70422_1646_1_1362 n K) (ec70422_1646_1_1496 n K)

omit [Fintype I] in
theorem ec70422_1646_1_1669 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 1)) ec70422_1646_1_1018) Bool.false :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_1018 Bool.false (nat_lit 1) (ec70422_1646_1_1660 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1672 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_989 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_1020 ec70422_1646_1_989) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_1020 ec70422_1646_1_989 Bool.false Bool.false (ec70422_1646_1_1669 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1675 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT ec70422_1646_1_409 ec70422_1646_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_608 ec70422_1646_1_510) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1456 n K I ec_h0 (ec70422_1646_1_1491 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1676 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_608 ec70422_1646_1_510) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1675 n K I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit [Fintype I] in
theorem ec70422_1646_1_1679 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_723 ec70422_1646_1_876) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1645 n K I ec_h0 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec70422_1646_1_666 n I ec_h0)).2.1 (ec70422_1646_1_1322 n I ec_h0))

omit [Fintype I] in
theorem ec70422_1646_1_1684 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_591 ec70422_1646_1_899) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1424 n K I ec_h0 (ec70422_1646_1_1542 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1687 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_949 ec70422_1646_1_1086) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_949 ec70422_1646_1_1086 Bool.true Bool.true (ec70422_1646_1_1114 n ec70422_1646_1_855 ec70422_1646_1_433 Bool.false Bool.true (ec70422_1646_1_1115 n ec70422_1646_1_849 Bool.false (nat_lit 349) (ec70422_1646_1_1117 n ec70422_1646_1_413 ec70422_1646_1_94 ec70422_1646_1_422 ec70422_1646_1_600 (ec70422_1646_1_1112 n ec70422_1646_1_388 ec70422_1646_1_408 (nat_lit 594) (ec70422_1646_1_1311 n)) (ec70422_1646_1_1118 n ec70422_1646_1_44 ec70422_1646_1_578 (nat_lit 256) (ec70422_1646_1_1109 n ec70422_1646_1_332 ec70422_1646_1_44 (ec70422_1646_1_1088 n) (ec70422_1646_1_1110 n))) ec70422_1646_1_262)) (ec70422_1646_1_1115 n ec70422_1646_1_401 Bool.true (nat_lit 204170) (ec70422_1646_1_1113 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_89 (nat_lit 0) ec70422_1646_1_382 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1111 n)) (ec70422_1646_1_1109 n (nat_lit 1) ec70422_1646_1_89 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3862684)) (ec70422_1646_1_1313 n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec70422_1646_1_1594 n)

omit [Fintype I] in
theorem ec70422_1646_1_1692 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_910 ec70422_1646_1_872) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1432 n K I ec_h0 (ec70422_1646_1_1564 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1694 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) ec70422_1646_1_1168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1111 n) (Nat.add ec70422_1646_1_1145 ec70422_1646_1_1168) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1646_1_1114 n ec70422_1646_1_1145 ec70422_1646_1_1168 Bool.true Bool.false (ec70422_1646_1_1687 n)

omit [Fintype I] in
theorem ec70422_1646_1_1697 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_977 ec70422_1646_1_946) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1489 n K I ec_h0 (ec70422_1646_1_1545 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1700 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_1020 ec70422_1646_1_989) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1672 n K I ec_h0 (ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_980 Bool.false (nat_lit 65535) (ec70422_1646_1_1223 n K I ec_h0 (ec70422_1646_1_353 K) (ec70422_1646_1_87 K) ec70422_1646_1_726 ec70422_1646_1_744 (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_412 (ec70422_1646_1_353 K) (ec70422_1646_1_1178 n K I ec_h0) (ec70422_1646_1_1298 n K I ec_h0)) (ec70422_1646_1_1219 n K I ec_h0 ec70422_1646_1_426 (ec70422_1646_1_87 K) (ec70422_1646_1_1203 n K I ec_h0) (ec70422_1646_1_1218 n K I ec_h0)) (ec70422_1646_1_841 K)))

omit [Fintype I] in
theorem ec70422_1646_1_1702 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_952 ec70422_1646_1_964) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1582 n K I ec_h0 (ec70422_1646_1_1505 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1703 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT (ec70422_1646_1_810 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1646_1_695 n K) ec70422_1646_1_402) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_602 ec70422_1646_1_895) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1409 n K I ec_h0 (ec70422_1646_1_1638 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1704 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_1098 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_1097 ec70422_1646_1_1098) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_1097 ec70422_1646_1_1098 Bool.false Bool.false (ec70422_1646_1_1702 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1706 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_979 ec70422_1646_1_1073) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_979 ec70422_1646_1_1073 Bool.false Bool.false (ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_968 Bool.false (nat_lit 104857599) (ec70422_1646_1_1195 n K I ec_h0 (ec70422_1646_1_353 K) (ec70422_1646_1_87 K) ec70422_1646_1_681 ec70422_1646_1_741 (ec70422_1646_1_1187 n K I ec_h0 ec70422_1646_1_352 (ec70422_1646_1_353 K) (ec70422_1646_1_1150 n K I ec_h0) (ec70422_1646_1_1315 n K I ec_h0)) (ec70422_1646_1_1191 n K I ec_h0 ec70422_1646_1_419 (ec70422_1646_1_87 K) (ec70422_1646_1_1174 n K I ec_h0) (ec70422_1646_1_1188 n K I ec_h0)) (ec70422_1646_1_841 K))) (ec70422_1646_1_1692 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1707 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_1169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_1140 ec70422_1646_1_1169) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_1140 ec70422_1646_1_1169 Bool.false Bool.true (ec70422_1646_1_1706 n K I ec_h0 hK)

omit [Fintype I] in
theorem ec70422_1646_1_1709 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_525 ec70422_1646_1_1022) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1468 n K I ec_h0 (ec70422_1646_1_1684 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1710 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_617 ec70422_1646_1_869) (Bool.or Bool.false Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1514 n K I ec_h0 (ec70422_1646_1_1676 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1711 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_1154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_1063 ec70422_1646_1_1154) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_1063 ec70422_1646_1_1154 Bool.true Bool.false (ec70422_1646_1_1709 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1712 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_862 ec70422_1646_1_1091) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1616 n K I ec_h0 (ec70422_1646_1_1642 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1715 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_1036 ec70422_1646_1_868) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1650 n K I ec_h0 (ec70422_1646_1_1630 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1720 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_1139 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_1099 ec70422_1646_1_1139) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_1099 ec70422_1646_1_1139 Bool.true Bool.true (ec70422_1646_1_1715 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1726 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_900 ec70422_1646_1_1121) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1560 n K I ec_h0 (ec70422_1646_1_1700 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1738 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_558 ec70422_1646_1_1012) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1549 n K I ec_h0 (ec70422_1646_1_1710 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1739 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_1170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_1051 ec70422_1646_1_1170) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_1051 ec70422_1646_1_1170 Bool.true Bool.false (ec70422_1646_1_1738 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1742 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_1097 ec70422_1646_1_1098) (Bool.or Bool.false Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1704 n K I ec_h0 (ec70422_1646_1_1697 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1748 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_1099 ec70422_1646_1_1139) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1720 n K I ec_h0 (ec70422_1646_1_1712 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1749 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_1278 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_1184 ec70422_1646_1_1278) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_1184 ec70422_1646_1_1278 Bool.true Bool.true (ec70422_1646_1_1748 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1750 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_1063 ec70422_1646_1_1154) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1711 n K I ec_h0 (ec70422_1646_1_1726 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1751 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_1280 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_1186 ec70422_1646_1_1280) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_1186 ec70422_1646_1_1280 Bool.true Bool.true (ec70422_1646_1_1750 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1757 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_1051 ec70422_1646_1_1170) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1739 n K I ec_h0 (ec70422_1646_1_1742 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1758 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_1281 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_1228 ec70422_1646_1_1281) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_1228 ec70422_1646_1_1281 Bool.true Bool.true (ec70422_1646_1_1757 n K I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1765 :
    ∀ (n K : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) ↦ ec70422_1646_1_1257 n K

omit [Fintype I] in
theorem ec70422_1646_1_1766 :
    ∀ (n K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1245 n K) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) ↦ ec70422_1646_1_1253 n K

omit [Fintype I] in
theorem ec70422_1646_1_1780 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_666 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1322 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1783 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_117 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_991 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1784 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_117 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_994 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1792 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)) (ec70422_1646_1_666 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_117 (nat_lit 1)) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1276 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1795 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1224 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1797 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1275 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1798 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1197 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1801 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) ec70422_1646_1_35 (ec70422_1646_1_828 n K I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1282 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1805 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1272 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1806 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1220 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1807 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1200 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1808 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_123 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1077 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1809 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_123 d) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1079 n K I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1817 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_47 K) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1646_1_47 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_47 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1646_1_1811 n K I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec70422_1646_1_684 n I ec_h0 (ec70422_1646_1_47 K)).2.2.2.2.2.1 (ec70422_1646_1_1780 n I ec_h0)) (ec70422_1646_1_1816 n K I ec_h0 h))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_542 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_448

omit g in
@[reducible] noncomputable def ec27162_7006_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_542

omit g in
@[reducible] noncomputable def ec27162_7006_1_1526 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14484252672) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14484252672) ec27162_7006_1_116) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14484252672) ec27162_7006_1_116 (ec27162_7006_1_1017 B K) (ec27162_7006_1_1194 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1541 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1558 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_448) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_448 ec27162_7006_1_97 (ec27162_7006_1_1473 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1562 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_237) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) ec27162_7006_1_237 (ec27162_7006_1_594 H K) (ec27162_7006_1_1461 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1565 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6007336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6007336) ec27162_7006_1_149) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6007336) ec27162_7006_1_149 (ec27162_7006_1_1093 B K) (ec27162_7006_1_1192 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1574 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_63 (ec27162_7006_1_1550 A D κ H c B K S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit g in
@[reducible] noncomputable def ec27162_7006_1_1581 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1542 A D κ H c B K S) (ec27162_7006_1_151 H)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1582 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_305 (ec27162_7006_1_1522 A D κ H c B K S) H

omit g in
@[reducible] noncomputable def ec27162_7006_1_1586 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14484252672) ec27162_7006_1_238 (ec27162_7006_1_1526 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1593 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_241 (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1601 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1593 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1604 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_786 A D κ H c S (ec27162_7006_1_1479 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1605 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec27162_7006_1_1601 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1610 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6007336) ec27162_7006_1_215 (ec27162_7006_1_1565 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1619 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_7006_1_109) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec27162_7006_1_109 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1325 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1624 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17179869188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17179869188) ec27162_7006_1_35) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17179869188) ec27162_7006_1_35 (ec27162_7006_1_1550 A D κ H c B K S) ec27162_7006_1_438

omit g in
@[reducible] noncomputable def ec27162_7006_1_1625 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_7006_1_27) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_143 (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_595 A H)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1635 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1102916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_542) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1102916) ec27162_7006_1_542 (ec27162_7006_1_47 K) (ec27162_7006_1_1558 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1645 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_117 (ec27162_7006_1_1625 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1647 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17179869188) ec27162_7006_1_122 (ec27162_7006_1_1624 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1654 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_7006_1_252 (ec27162_7006_1_1619 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1664 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_7006_1_22) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_140 (ec27162_7006_1_1601 A D κ H c B K S) ec27162_7006_1_439

omit g in
@[reducible] noncomputable def ec27162_7006_1_1666 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_344) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_344 (ec27162_7006_1_1129 B K) (ec27162_7006_1_1375 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1686 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_7006_1_146) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_209 (ec27162_7006_1_1601 A D κ H c B K S) (ec27162_7006_1_704 B)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1687 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_362) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) ec27162_7006_1_362 (ec27162_7006_1_753 H K) (ec27162_7006_1_1562 H K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1689 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 60) ec27162_7006_1_55) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 60) ec27162_7006_1_55 (ec27162_7006_1_1151 B K) (ec27162_7006_1_1466 H B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1701 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 265320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 265320) ec27162_7006_1_145) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 265320) ec27162_7006_1_145 (ec27162_7006_1_1542 A D κ H c B K S) ec27162_7006_1_955

omit g in
@[reducible] noncomputable def ec27162_7006_1_1709 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_316 (ec27162_7006_1_1686 A D κ H c B K S)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1722 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 222732412) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 222732412) ec27162_7006_1_437) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 222732412) ec27162_7006_1_437 (ec27162_7006_1_474 B K) (ec27162_7006_1_1666 B K)

omit g in
@[reducible] noncomputable def ec27162_7006_1_1725 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2800) ec27162_7006_1_471) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2800) ec27162_7006_1_471 ec27162_7006_1_89 (ec27162_7006_1_1687 H K)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

lemma H_pos : 0 < g.H := lt_of_lt_of_le (by norm_num) g.H_large

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


