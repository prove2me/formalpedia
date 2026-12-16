-- Prove2me | Definitions.hex_e0.hex_42.Def_OAIQ844VE300
-- name    : OAIQ844VE300
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:38.608789+00:00
-- url     : https://prove2.me/theorems/e042b501-4a72-589b-b397-475132cb8ab7
-- title:
--   Definitions bundle OAIQ844VE300 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 353 declarations of OpenAI's Lean: 303 definitions and 50 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1029`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1038`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1052`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1055`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1060`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1069`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1083`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1085`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1091`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1200`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1228` and 263 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE287`, `OAIQ844VE288`, `OAIQ844VE289`, `OAIQ844VE290`, `OAIQ844VE291` and `OAIQ844VE292` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE314`, `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE318`, `OAIQ844VE319`, `OAIQ844VE320`, `OAIQ844VE321`, `OAIQ844VE323`, `OAIQ844VE324` and `OAIQ844VE327`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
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
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e2.hex_79.Def_OAIQ844VE287
import Definitions.hex_d2.hex_8f.Def_OAIQ844VE288
import Definitions.hex_d7.hex_f0.Def_OAIQ844VE289
import Definitions.hex_c1.hex_8c.Def_OAIQ844VE290
import Definitions.hex_51.hex_3a.Def_OAIQ844VE291
import Definitions.hex_6f.hex_d3.Def_OAIQ844VE292

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_225 :
    Nat :=
  ec97860_2686_1_171 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_311 :
    Nat :=
  ec97860_2686_1_266 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_356 :
    Nat :=
  Nat.mul (nat_lit 42471420) ec97860_2686_1_190

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_362 :
    Nat :=
  ec97860_2686_1_163 ec97860_2686_1_41

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_380 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_384 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_232

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_389 :
    Nat :=
  ec97860_2686_1_158 ec97860_2686_1_10

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_408 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_354

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_433 :
    Nat :=
  ec97860_2686_1_417 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_520 :
    Nat :=
  ec97860_2686_1_408 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_521 :
    Nat :=
  ec97860_2686_1_270 ec97860_2686_1_55

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_535 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_406

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_556 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42471419)) ec97860_2686_1_384

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_580 :
    Nat :=
  ec97860_2686_1_424 ec97860_2686_1_7

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_587 :
    Nat :=
  ec97860_2686_1_411 ec97860_2686_1_0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_611 :
    Nat :=
  Nat.mul (nat_lit 128) ec97860_2686_1_508

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_621 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_526

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_627 :
    Nat :=
  ec97860_2686_1_271 ec97860_2686_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_634 :
    Nat :=
  ec97860_2686_1_408 ec97860_2686_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_642 :
    Nat :=
  ec97860_2686_1_407 ec97860_2686_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_649 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_657 :
    Nat :=
  Nat.mul (nat_lit 425) ec97860_2686_1_643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_664 :
    Nat :=
  Nat.mul (nat_lit 42471424) ec97860_2686_1_642

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_665 :
    Nat :=
  ec97860_2686_1_411 ec97860_2686_1_104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_673 :
    Nat :=
  ec97860_2686_1_407 ec97860_2686_1_131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_677 :
    Nat :=
  ec97860_2686_1_408 ec97860_2686_1_131

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_680 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_634

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_688 :
    Nat :=
  Nat.mul (nat_lit 297) ec97860_2686_1_615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_712 :
    Nat → Nat :=
  Nat.add ec97860_2686_1_688

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_715 :
    Nat :=
  Nat.mul (nat_lit 64) ec97860_2686_1_665

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_717 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_720 :
    Nat :=
  ec97860_2686_1_408 ec97860_2686_1_224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_727 :
    Nat :=
  Nat.add ec97860_2686_1_193 ec97860_2686_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_729 :
    Nat :=
  ec97860_2686_1_407 ec97860_2686_1_224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_732 :
    Nat :=
  ec97860_2686_1_424 ec97860_2686_1_218

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_752 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_717

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_754 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_730

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_760 :
    Nat :=
  Nat.add ec97860_2686_1_356 ec97860_2686_1_362

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_795 :
    Nat :=
  ec97860_2686_1_561 ec97860_2686_1_382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_833 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_794

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_843 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_817

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_844 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_833

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_849 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_851 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_817

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_860 :
    Nat :=
  Nat.add ec97860_2686_1_460 ec97860_2686_1_640

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_862 :
    Nat :=
  ec97860_2686_1_849 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_866 :
    Nat :=
  ec97860_2686_1_843 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_871 :
    Nat :=
  ec97860_2686_1_851 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_872 :
    Nat :=
  ec97860_2686_1_844 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_879 :
    Nat :=
  Nat.add ec97860_2686_1_580 ec97860_2686_1_433

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_900 :
    Nat :=
  Nat.add ec97860_2686_1_627 ec97860_2686_1_621

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_904 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_79

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_906 :
    Nat :=
  ec97860_2686_1_711 ec97860_2686_1_535

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_917 :
    Nat :=
  Nat.add ec97860_2686_1_520 ec97860_2686_1_677

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_927 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_14

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_935 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_79

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_936 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_14

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_943 :
    Nat :=
  ec97860_2686_1_80 ec97860_2686_1_860

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_944 :
    Nat :=
  ec97860_2686_1_77 ec97860_2686_1_879

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_959 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_123

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_960 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_927

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_964 :
    Nat :=
  ec97860_2686_1_712 ec97860_2686_1_611

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_966 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_123

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_968 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_117

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_969 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec97860_2686_1_936

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_975 :
    Nat :=
  ec97860_2686_1_649 ec97860_2686_1_676

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_977 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_935

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_980 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_117

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_982 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_927

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1004 :
    Nat :=
  ec97860_2686_1_649 ec97860_2686_1_739

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1006 :
    Nat :=
  Nat.add ec97860_2686_1_673 ec97860_2686_1_680

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1007 :
    Nat :=
  Nat.add ec97860_2686_1_754 ec97860_2686_1_523

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1012 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_184

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1018 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_221

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1029 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_221

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1033 :
    Nat :=
  Nat.mul (nat_lit 1) ec97860_2686_1_968

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1035 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_184

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1038 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 55340232221128654763)) ec97860_2686_1_982

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1041 :
    Nat :=
  ec97860_2686_1_25 ec97860_2686_1_977

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1043 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_975

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1049 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_403

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1052 :
    Nat :=
  Nat.add ec97860_2686_1_664 ec97860_2686_1_720

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1054 :
    Nat :=
  Nat.mul (nat_lit 256) ec97860_2686_1_1012

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1055 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1060 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_403

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1069 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1082 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1004

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1083 :
    Nat :=
  Nat.mul (nat_lit 594) ec97860_2686_1_1069

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1085 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_529

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1091 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_529

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1106 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1108 :
    Nat :=
  ec97860_2686_1_712 ec97860_2686_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1115 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1127 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_595

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1132 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1133 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_1115

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1136 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1142 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_595

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1158 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_692

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1164 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_682

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1165 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.threshold_one n c (ec97860_2686_1_1096 n c H I A ec_h0 ec_h2 C h) hc

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1170 :
    Nat :=
  Nat.mul (nat_lit 10) ec97860_2686_1_1136

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1174 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_692

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1176 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1200 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_723

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1201 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_717

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1204 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_717

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1209 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_723

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1225 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1228 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_756

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1231 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1232 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_756

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1233 :
    Nat :=
  Nat.mul (nat_lit 20) ec97860_2686_1_1209

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1243 :
    Nat :=
  Nat.add ec97860_2686_1_729 ec97860_2686_1_917

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1245 :
    Nat :=
  ec97860_2686_1_844 ec97860_2686_1_794

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1247 :
    Nat :=
  ec97860_2686_1_843 ec97860_2686_1_793

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1248 :
    Nat :=
  ec97860_2686_1_851 ec97860_2686_1_793

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1256 :
    Nat :=
  ec97860_2686_1_849 ec97860_2686_1_794

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1265 :
    Nat :=
  ec97860_2686_1_1119 ec97860_2686_1_508

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1276 :
    Nat :=
  Nat.add ec97860_2686_1_1007 ec97860_2686_1_676

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1298 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1300 :
    Nat :=
  ec97860_2686_1_47 ec97860_2686_1_1276

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1329 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 d) :=
  ec97860_2686_1_476 ec97860_2686_1_1237

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1334 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 d t :=
  ec97860_2686_1_481 ec97860_2686_1_1237

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1343 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 ec97860_2686_1_364 ec97860_2686_1_1237 :=
  ec97860_2686_1_465 ec97860_2686_1_1237

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1346 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 ec97860_2686_1_364 ec97860_2686_1_1238 :=
  ec97860_2686_1_465 ec97860_2686_1_1238

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1348 :
    Nat :=
  Nat.add ec97860_2686_1_862 ec97860_2686_1_959

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_364 d) :=
  ec97860_2686_1_504 ec97860_2686_1_1238

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1353 :
    Nat :=
  Nat.add ec97860_2686_1_969 ec97860_2686_1_862

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1355 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 d) :=
  ec97860_2686_1_476 ec97860_2686_1_1238

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1356 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 d t :=
  ec97860_2686_1_481 ec97860_2686_1_1238

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1367 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_364 d) :=
  ec97860_2686_1_504 ec97860_2686_1_1237

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 ec97860_2686_1_210 ec97860_2686_1_1280 :=
  ec97860_2686_1_310 ec97860_2686_1_1280

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1441 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_210 d) :=
  ec97860_2686_1_307 ec97860_2686_1_1280

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1442 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_210 d) :=
  ec97860_2686_1_405 ec97860_2686_1_1280

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 d t :=
  ec97860_2686_1_309 ec97860_2686_1_1280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1459 :
    Nat :=
  ec97860_2686_1_49 ec97860_2686_1_1353

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1483 :
    Nat :=
  Nat.add ec97860_2686_1_966 ec97860_2686_1_960

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1505 :
    Nat :=
  Nat.add ec97860_2686_1_904 ec97860_2686_1_1055

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1525 :
    Nat :=
  Nat.add ec97860_2686_1_1069 ec97860_2686_1_980

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1528 :
    Nat :=
  Nat.add ec97860_2686_1_1033 ec97860_2686_1_1035

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1532 :
    Nat :=
  ec97860_2686_1_25 ec97860_2686_1_1505

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1541 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1525

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1566 :
    Nat :=
  Nat.add ec97860_2686_1_866 ec97860_2686_1_1232

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1570 :
    Nat :=
  Nat.add ec97860_2686_1_1060 ec97860_2686_1_1106

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1571 :
    Nat :=
  Nat.add ec97860_2686_1_1083 ec97860_2686_1_1054

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1591 :
    Nat :=
  ec97860_2686_1_74 ec97860_2686_1_1571

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1592 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1570

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1593 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1566

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1595 :
    Nat :=
  Nat.add ec97860_2686_1_1029 ec97860_2686_1_1204

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1596 :
    Nat :=
  Nat.add ec97860_2686_1_1164 ec97860_2686_1_1049

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1602 :
    Nat :=
  Nat.add ec97860_2686_1_1170 ec97860_2686_1_1085

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1625 :
    Nat :=
  Nat.add ec97860_2686_1_1091 ec97860_2686_1_1200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1631 :
    Nat :=
  Nat.add ec97860_2686_1_1176 ec97860_2686_1_1142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1635 :
    Nat :=
  ec97860_2686_1_45 ec97860_2686_1_1602

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1644 :
    Nat :=
  Nat.add ec97860_2686_1_1201 ec97860_2686_1_1142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1645 :
    Nat :=
  Nat.add ec97860_2686_1_1052 ec97860_2686_1_1243

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1649 :
    Nat :=
  ec97860_2686_1_45 ec97860_2686_1_1625

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1651 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1631

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1653 :
    Nat :=
  Nat.add ec97860_2686_1_964 ec97860_2686_1_1300

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1655 :
    Nat :=
  Nat.add ec97860_2686_1_1228 ec97860_2686_1_1132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1657 :
    Nat :=
  Nat.add ec97860_2686_1_1133 ec97860_2686_1_1225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1666 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1644

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1668 :
    Nat :=
  Nat.add ec97860_2686_1_1247 ec97860_2686_1_1132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1671 :
    Nat :=
  Nat.add ec97860_2686_1_1233 ec97860_2686_1_1158

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1678 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1655

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1687 :
    Nat :=
  Nat.add ec97860_2686_1_1174 ec97860_2686_1_1248

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1691 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1671

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1693 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1668

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1701 :
    Nat :=
  Nat.add ec97860_2686_1_1108 ec97860_2686_1_1298

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1707 :
    Nat :=
  ec97860_2686_1_35 ec97860_2686_1_1687

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1708 :
    Nat :=
  Nat.add ec97860_2686_1_1528 ec97860_2686_1_871

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1709 :
    Nat :=
  Nat.add ec97860_2686_1_1231 ec97860_2686_1_1256

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1720 :
    Nat :=
  ec97860_2686_1_5 ec97860_2686_1_1708

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1730 :
    Nat :=
  Nat.add ec97860_2686_1_1041 ec97860_2686_1_1532

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1738 :
    Nat :=
  Nat.add ec97860_2686_1_872 ec97860_2686_1_1595

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1740 :
    Nat :=
  Nat.add ec97860_2686_1_1245 ec97860_2686_1_1348

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1744 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1738

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1751 :
    Nat :=
  Nat.add ec97860_2686_1_1018 ec97860_2686_1_1596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1760 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1751

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1771 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_325 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1777 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1772 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1779 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1772 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1800 :
    Nat :=
  Nat.add ec97860_2686_1_1709 ec97860_2686_1_1038

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1811 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_354 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1813 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1814 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169885708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_354 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1815 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1817 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1812 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1812 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1812 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1812 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1818 :
    Nat :=
  Nat.add ec97860_2686_1_1541 ec97860_2686_1_1591

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1819 :
    Nat :=
  Nat.add ec97860_2686_1_1459 ec97860_2686_1_1657

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1828 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 ec97860_2686_1_182 ec97860_2686_1_1014 :=
  ec97860_2686_1_1356 ec97860_2686_1_182 ec97860_2686_1_85 ec97860_2686_1_1014 ec97860_2686_1_1346

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1832 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_387 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 ec97860_2686_1_182 ec97860_2686_1_1010 :=
  ec97860_2686_1_1334 ec97860_2686_1_182 ec97860_2686_1_83 ec97860_2686_1_1010 ec97860_2686_1_1343

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1839 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1831 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1841 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1831 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1848 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1812 I A ec_h0 ec_h2) ec97860_2686_1_160 ec97860_2686_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1812 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec97860_2686_1_160) (Nat.mul n ec97860_2686_1_634) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1812 I A ec_h0 ec_h2) ec97860_2686_1_160 ec97860_2686_1_634

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1854 :
    Nat :=
  Nat.add ec97860_2686_1_1691 ec97860_2686_1_1593

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 ec97860_2686_1_105 ec97860_2686_1_781 :=
  ec97860_2686_1_1446 ec97860_2686_1_105 ec97860_2686_1_783 ec97860_2686_1_781 ec97860_2686_1_1430

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1867 :
    Nat :=
  Nat.add ec97860_2686_1_1483 ec97860_2686_1_1760

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1868 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) ec97860_2686_1_41 ec97860_2686_1_473 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) ec97860_2686_1_41 (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_473 (ec97860_2686_1_1480 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1870 :
    Nat :=
  Nat.add ec97860_2686_1_1649 ec97860_2686_1_1707

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1890 :
    Nat :=
  Nat.add ec97860_2686_1_1666 ec97860_2686_1_1740

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1891 :
    Nat :=
  Nat.add ec97860_2686_1_1693 ec97860_2686_1_1730

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1903 :
    Nat :=
  Nat.add ec97860_2686_1_1592 ec97860_2686_1_1819

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1911 :
    Nat :=
  Nat.add ec97860_2686_1_1720 ec97860_2686_1_1818

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1914 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec97860_2686_1_210 ec97860_2686_1_1280 ec97860_2686_1_56 ec97860_2686_1_330 :=
  ec97860_2686_1_1446 ec97860_2686_1_56 ec97860_2686_1_160 ec97860_2686_1_330 ec97860_2686_1_1855

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1923 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 ec97860_2686_1_103 ec97860_2686_1_772 :=
  ec97860_2686_1_1334 ec97860_2686_1_103 ec97860_2686_1_85 ec97860_2686_1_772 ec97860_2686_1_1837

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1924 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 ec97860_2686_1_103 ec97860_2686_1_765 :=
  ec97860_2686_1_1356 ec97860_2686_1_103 ec97860_2686_1_94 ec97860_2686_1_765 ec97860_2686_1_1828

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1926 :
    Nat :=
  Nat.add ec97860_2686_1_1635 ec97860_2686_1_1854

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1946 :
    Nat :=
  Nat.add ec97860_2686_1_1678 ec97860_2686_1_1870

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1952 :
    Nat :=
  Nat.add ec97860_2686_1_1651 ec97860_2686_1_1890

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1956 :
    Nat :=
  Nat.add ec97860_2686_1_1744 ec97860_2686_1_1867

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2001 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237 ec97860_2686_1_51 ec97860_2686_1_344 :=
  ec97860_2686_1_1334 ec97860_2686_1_51 ec97860_2686_1_160 ec97860_2686_1_344 ec97860_2686_1_1923

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2006 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238 ec97860_2686_1_51 ec97860_2686_1_336 :=
  ec97860_2686_1_1356 ec97860_2686_1_51 ec97860_2686_1_160 ec97860_2686_1_336 ec97860_2686_1_1924

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2042 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2) ec97860_2686_1_4 (ec97860_2686_1_1193 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1615 I A ec_h0 ec_h2 ec97860_2686_1_4 ec97860_2686_1_160 (ec97860_2686_1_1193 I A ec_h0 ec_h2) (ec97860_2686_1_1905 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2078 :
    Nat :=
  Nat.add ec97860_2686_1_1800 ec97860_2686_1_1952

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2080 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_224 (ec97860_2686_1_1547 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1813 I A ec_h0 ec_h2 ec97860_2686_1_224 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1547 I A ec_h0 ec_h2) (ec97860_2686_1_1815 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2084 :
    Nat :=
  Nat.add ec97860_2686_1_1891 ec97860_2686_1_1926

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2094 :
    Nat :=
  Nat.add ec97860_2686_1_1956 ec97860_2686_1_1903

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2096 :
    Nat :=
  Nat.add ec97860_2686_1_1911 ec97860_2686_1_1946

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2102 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_131 (ec97860_2686_1_1319 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1813 I A ec_h0 ec_h2 ec97860_2686_1_131 ec97860_2686_1_283 (ec97860_2686_1_1319 I A ec_h0 ec_h2) (ec97860_2686_1_2080 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2114 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_70 (ec97860_2686_1_1186 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1813 I A ec_h0 ec_h2 ec97860_2686_1_70 ec97860_2686_1_160 (ec97860_2686_1_1186 I A ec_h0 ec_h2) (ec97860_2686_1_2102 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2569 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_224 (ec97860_2686_1_1547 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2080 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2573 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_70 (ec97860_2686_1_1186 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2114 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2575 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1812 I A ec_h0 ec_h2) ec97860_2686_1_160 ec97860_2686_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1812 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec97860_2686_1_160) (Nat.mul n ec97860_2686_1_634) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1848 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2576 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1815 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2608 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1841 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2609 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1831 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1839 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2612 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2) ec97860_2686_1_120 (ec97860_2686_1_1327 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2041 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2615 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1777 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2616 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2) ec97860_2686_1_209 ec97860_2686_1_1316 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2021 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2621 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1772 I A ec_h0 ec_h2) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1772 I A ec_h0 ec_h2) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1779 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2622 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1812 I A ec_h0 ec_h2) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1812 I A ec_h0 ec_h2) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1812 I A ec_h0 ec_h2) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1817 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2623 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169885684) ec97860_2686_1_112 (ec97860_2686_1_1312 I A ec_h0 ec_h2) ec97860_2686_1_41 ec97860_2686_1_473 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1868 I A ec_h0 ec_h2

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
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

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_104 :
    Nat :=
  ec73929_4268_1_73 ec73929_4268_1_46

end

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_6895_1_63 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (ec73929_6895_1_40 B K H a)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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
@[reducible] noncomputable def ec27162_8072_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_311

omit g in
@[reducible] noncomputable def ec27162_8072_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_366

omit g in
@[reducible] noncomputable def ec27162_8072_1_610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_470

omit g in
@[reducible] noncomputable def ec27162_8072_1_691 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_518

omit g in
@[reducible] noncomputable def ec27162_8072_1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_535

omit g in
@[reducible] noncomputable def ec27162_8072_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_522

omit g in
@[reducible] noncomputable def ec27162_8072_1_806 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_698

omit g in
@[reducible] noncomputable def ec27162_8072_1_821 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_610

omit g in
@[reducible] noncomputable def ec27162_8072_1_845 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_691

omit g in
@[reducible] noncomputable def ec27162_8072_1_897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_697

omit g in
@[reducible] noncomputable def ec27162_8072_1_902 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_748

omit g in
@[reducible] noncomputable def ec27162_8072_1_952 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_902

omit g in
@[reducible] noncomputable def ec27162_8072_1_955 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_806

omit g in
@[reducible] noncomputable def ec27162_8072_1_980 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_821

omit g in
@[reducible] noncomputable def ec27162_8072_1_994 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_845

omit g in
@[reducible] noncomputable def ec27162_8072_1_1002 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_897

omit g in
@[reducible] noncomputable def ec27162_8072_1_1037 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_952

omit g in
@[reducible] noncomputable def ec27162_8072_1_1045 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_994

omit g in
@[reducible] noncomputable def ec27162_8072_1_1065 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_980

omit g in
@[reducible] noncomputable def ec27162_8072_1_1066 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_955

omit g in
@[reducible] noncomputable def ec27162_8072_1_1067 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1002

omit g in
@[reducible] noncomputable def ec27162_8072_1_1115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1037

omit g in
@[reducible] noncomputable def ec27162_8072_1_1121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1066

omit g in
@[reducible] noncomputable def ec27162_8072_1_1126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1065

omit g in
@[reducible] noncomputable def ec27162_8072_1_1132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1045

omit g in
@[reducible] noncomputable def ec27162_8072_1_1153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1067

omit g in
@[reducible] noncomputable def ec27162_8072_1_1168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1115

omit g in
@[reducible] noncomputable def ec27162_8072_1_1173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126

omit g in
@[reducible] noncomputable def ec27162_8072_1_1174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1132

omit g in
@[reducible] noncomputable def ec27162_8072_1_1176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1121

omit g in
@[reducible] noncomputable def ec27162_8072_1_1177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1153

omit g in
@[reducible] noncomputable def ec27162_8072_1_1202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1173

omit g in
@[reducible] noncomputable def ec27162_8072_1_1207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1177

omit g in
@[reducible] noncomputable def ec27162_8072_1_1210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1176

omit g in
@[reducible] noncomputable def ec27162_8072_1_1211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1174

omit g in
@[reducible] noncomputable def ec27162_8072_1_1215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1168

omit g in
@[reducible] noncomputable def ec27162_8072_1_1252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1207

omit g in
@[reducible] noncomputable def ec27162_8072_1_1263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1211

omit g in
@[reducible] noncomputable def ec27162_8072_1_1268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1210

omit g in
@[reducible] noncomputable def ec27162_8072_1_1284 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1268

omit g in
@[reducible] noncomputable def ec27162_8072_1_1290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1263

omit g in
@[reducible] noncomputable def ec27162_8072_1_1300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1252

omit g in
@[reducible] noncomputable def ec27162_8072_1_1326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1300

omit g in
@[reducible] noncomputable def ec27162_8072_1_1340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1290

omit g in
@[reducible] noncomputable def ec27162_8072_1_1379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1326

omit g in
@[reducible] noncomputable def ec27162_8072_1_1387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1340

omit g in
@[reducible] noncomputable def ec27162_8072_1_1414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1379

omit g in
@[reducible] noncomputable def ec27162_8072_1_1471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1414

omit g in
@[reducible] noncomputable def ec27162_8072_1_1506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1471

omit g in
@[reducible] noncomputable def ec27162_8072_1_1580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1506

omit g in
@[reducible] noncomputable def ec27162_8072_1_1628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1580

omit g in
@[reducible] noncomputable def ec27162_8072_1_2338 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_366) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_366 B (ec27162_8072_1_2296 A D κ H c S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2341 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) ec27162_8072_1_314) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) ec27162_8072_1_314 ec27162_8072_1_1179 (ec27162_8072_1_2101 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2345 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_169) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) ec27162_8072_1_169 (ec27162_8072_1_1526 H B) (ec27162_8072_1_1892 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2380 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @Matrix.det.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (ec27162_8072_1_1980 A D κ H c S) (ec27162_8072_1_1452 A D κ H c S) Int Int.instCommRing

omit g in
@[reducible] noncomputable def ec27162_8072_1_2384 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) ec27162_8072_1_361) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) ec27162_8072_1_361 (ec27162_8072_1_108 H) (ec27162_8072_1_2319 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2393 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_698) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_698 (ec27162_8072_1_266 K) (ec27162_8072_1_2300 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2394 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_610) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_610 ec27162_8072_1_1179 (ec27162_8072_1_2143 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2404 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_342 (ec27162_8072_1_2034 A D κ H c S) (ec27162_8072_1_1535 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2418 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_518) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_518 (ec27162_8072_1_109 B) (ec27162_8072_1_2326 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2423 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2404 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2428 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec27162_8072_1_207) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec27162_8072_1_207 (ec27162_8072_1_1535 H B) (ec27162_8072_1_2075 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2431 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) ec27162_8072_1_175) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) ec27162_8072_1_175 (ec27162_8072_1_1535 H B) (ec27162_8072_1_2077 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2493 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_821) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_821 (ec27162_8072_1_7 c) (ec27162_8072_1_2394 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2494 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) ec27162_8072_1_190) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) ec27162_8072_1_190 (ec27162_8072_1_1815 H B) (ec27162_8072_1_2076 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2508 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_347) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) ec27162_8072_1_347 ec27162_8072_1_1179 (ec27162_8072_1_2345 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2515 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_806) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_806 (ec27162_8072_1_706 H B) (ec27162_8072_1_2393 H K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2535 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_691) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_691 (ec27162_8072_1_933 H B) (ec27162_8072_1_2418 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2539 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_487 (ec27162_8072_1_2016 A D κ H c S) (ec27162_8072_1_2068 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2544 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_902) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_902 ec27162_8072_1_1493 (ec27162_8072_1_2304 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2546 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_2539 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2556 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_535) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_535 ec27162_8072_1_1493 (ec27162_8072_1_2338 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2559 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_980) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_980 ec27162_8072_1_137 (ec27162_8072_1_2493 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2576 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_455) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) ec27162_8072_1_455 (ec27162_8072_1_785 H B) (ec27162_8072_1_2508 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2578 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_955) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_955 (ec27162_8072_1_109 B) (ec27162_8072_1_2515 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2588 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_697) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_697 c (ec27162_8072_1_2556 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2592 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_952) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_952 ec27162_8072_1_137 (ec27162_8072_1_2544 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2619 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1065) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1065 ec27162_8072_1_147 (ec27162_8072_1_2559 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2625 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_703) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) ec27162_8072_1_703 (ec27162_8072_1_551 H B) (ec27162_8072_1_2576 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2629 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1066) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_1066 (ec27162_8072_1_111 K) (ec27162_8072_1_2578 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2639 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1037) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1037 ec27162_8072_1_144 (ec27162_8072_1_2592 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2641 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_845) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_845 (ec27162_8072_1_1410 B) (ec27162_8072_1_2535 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2666 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_897) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_897 (ec27162_8072_1_1343 B) (ec27162_8072_1_2588 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2667 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_994) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_994 ec27162_8072_1_151 (ec27162_8072_1_2641 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2674 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1115) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1115 ec27162_8072_1_147 (ec27162_8072_1_2639 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2687 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1002) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1002 (ec27162_8072_1_153 B) (ec27162_8072_1_2666 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2689 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1045) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1045 ec27162_8072_1_135 (ec27162_8072_1_2667 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2690 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1126 ec27162_8072_1_1536 (ec27162_8072_1_2619 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2693 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1168) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1168 K (ec27162_8072_1_2674 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2697 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1121) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_1121 ec27162_8072_1_1536 (ec27162_8072_1_2629 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2707 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) ec27162_8072_1_854) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) ec27162_8072_1_854 (ec27162_8072_1_1815 H B) (ec27162_8072_1_2625 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2719 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1132) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1132 ec27162_8072_1_147 (ec27162_8072_1_2689 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2722 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1215) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1215 H (ec27162_8072_1_2693 B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2723 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1067) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1067 (ec27162_8072_1_945 H c) (ec27162_8072_1_2687 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2736 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1176) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_1176 ec27162_8072_1_137 (ec27162_8072_1_2697 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2745 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1174) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1174 ec27162_8072_1_144 (ec27162_8072_1_2719 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2747 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1173) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1173 (ec27162_8072_1_1409 B) (ec27162_8072_1_2690 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2752 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1210) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_1210 ec27162_8072_1_148 (ec27162_8072_1_2736 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2754 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1153) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1153 (ec27162_8072_1_789 H c) (ec27162_8072_1_2723 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2762 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1202 ec27162_8072_1_148 (ec27162_8072_1_2747 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2764 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1211) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1211 (ec27162_8072_1_946 H c) (ec27162_8072_1_2745 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2766 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1268) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_1268 ec27162_8072_1_141 (ec27162_8072_1_2752 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2782 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1263) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1263 (ec27162_8072_1_108 H) (ec27162_8072_1_2764 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2788 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_1284) :=
  fun (H B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_1284 ec27162_8072_1_147 (ec27162_8072_1_2766 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2802 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1290) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1290 (ec27162_8072_1_253 c) (ec27162_8072_1_2782 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2827 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1340) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1340 ec27162_8072_1_137 (ec27162_8072_1_2802 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2834 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1177) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1177 (ec27162_8072_1_2546 A D κ H c B S) (ec27162_8072_1_2754 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2835 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) ec27162_8072_1_1387) :=
  fun (H c B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) ec27162_8072_1_1387 (ec27162_8072_1_7 c) (ec27162_8072_1_2827 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2869 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1207) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1207 (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2834 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2886 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1252) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1252 (ec27162_8072_1_2096 H B) (ec27162_8072_1_2869 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2890 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1300) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1300 (ec27162_8072_1_946 H c) (ec27162_8072_1_2886 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2891 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1326) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1326 (ec27162_8072_1_108 H) (ec27162_8072_1_2890 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2902 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1379) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1379 (ec27162_8072_1_253 c) (ec27162_8072_1_2891 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2905 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1414) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1414 (ec27162_8072_1_1696 A D κ H c S) (ec27162_8072_1_2902 A D κ H c B S)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2909 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) ec27162_8072_1_1471) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) ec27162_8072_1_1471 (ec27162_8072_1_1556 H B) (ec27162_8072_1_2905 A D κ H c B S)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


