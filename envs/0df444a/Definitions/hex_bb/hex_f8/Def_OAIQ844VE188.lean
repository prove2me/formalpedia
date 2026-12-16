-- Prove2me | Definitions.hex_bb.hex_f8.Def_OAIQ844VE188
-- name    : OAIQ844VE188
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:08:21.743738+00:00
-- url     : https://prove2.me/theorems/bbf8430c-cfce-5639-8f96-4890f7558670
-- title:
--   Definitions bundle OAIQ844VE188 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 456 declarations of OpenAI's Lean: 208 definitions and 248 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1005`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1018`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1054`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1092`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1204`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1272`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1282`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1310`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1363`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1384`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1396`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1403` and 168 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean), [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE167`, `OAIQ844VE169` and `OAIQ844VE170` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE203`, `OAIQ844VE204`, `OAIQ844VE205` and `OAIQ844VE206`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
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
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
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
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_85.hex_2a.Def_OAIQ844VE167
import Definitions.hex_54.hex_47.Def_OAIQ844VE169
import Definitions.hex_4f.hex_ed.Def_OAIQ844VE170

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_465 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_197 H OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec9403_3318_1_221 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_477 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_3318_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec9403_3318_1_125 H (ec9403_3318_1_221 I A ec_h0 ec_h2 C n H h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_499 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero H (ec9403_3318_1_465 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_618 :
    Nat :=
  ec9403_3318_1_606 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_628 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_5

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_636 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_3318_1_616

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_638 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_5

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_650 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_652 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_638

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_656 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_664 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_159

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_671 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_3318_1_650

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_674 :
    Nat :=
  ec9403_3318_1_37 ec9403_3318_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_678 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_3318_1_667

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_681 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_3318_1_664

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_685 :
    Nat :=
  ec9403_3318_1_25 ec9403_3318_1_671

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_697 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_301

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_701 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_7 H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_200 (ec9403_3318_1_7 H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec9403_3318_1_200 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)) (ec9403_3318_1_477 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_710 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_377

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_716 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_429

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_724 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_429

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_730 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_732 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_736 :
    Nat :=
  Nat.mul (nat_lit 12) ec9403_3318_1_724

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_746 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_470

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_754 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_484

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_800 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_558

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_802 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_558

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_805 :
    Nat :=
  ec9403_3318_1_606 ec9403_3318_1_573

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_807 :
    Nat :=
  ec9403_3318_1_604 ec9403_3318_1_573

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_809 :
    Nat :=
  Nat.mul (nat_lit 1) ec9403_3318_1_805

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_818 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec9403_3318_1_582 I A C H).1 (ec9403_3318_1_201 I A C ec9403_3318_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (ec9403_3318_1_499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_841 :
    Nat :=
  Nat.add ec9403_3318_1_628 ec9403_3318_1_667

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_846 :
    Nat :=
  Nat.add ec9403_3318_1_681 ec9403_3318_1_636

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_850 :
    Nat :=
  ec9403_3318_1_37 ec9403_3318_1_841

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_858 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10)) ec9403_3318_1_846

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_863 :
    Nat :=
  Nat.add ec9403_3318_1_656 ec9403_3318_1_710

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_864 :
    Nat :=
  Nat.add ec9403_3318_1_674 ec9403_3318_1_685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_872 :
    Nat :=
  ec9403_3318_1_25 ec9403_3318_1_863

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_888 :
    Nat :=
  Nat.add ec9403_3318_1_736 ec9403_3318_1_697

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_893 :
    Nat :=
  ec9403_3318_1_25 ec9403_3318_1_888

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_897 :
    Nat :=
  Nat.add ec9403_3318_1_809 ec9403_3318_1_618

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_909 :
    Nat :=
  Nat.add ec9403_3318_1_746 ec9403_3318_1_716

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_916 :
    Nat :=
  Nat.add ec9403_3318_1_730 ec9403_3318_1_750

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_917 :
    Nat :=
  Nat.add ec9403_3318_1_664 ec9403_3318_1_807

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_919 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3071)) ec9403_3318_1_909

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_922 :
    Nat :=
  ec9403_3318_1_20 ec9403_3318_1_917

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_923 :
    Nat :=
  ec9403_3318_1_20 ec9403_3318_1_916

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_960 :
    Nat :=
  Nat.add ec9403_3318_1_802 ec9403_3318_1_732

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_963 :
    Nat :=
  ec9403_3318_1_20 ec9403_3318_1_960

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_971 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632 ec9403_3318_1_52 ec9403_3318_1_292 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632 ec9403_3318_1_52 ec9403_3318_1_472 ec9403_3318_1_292 ec9403_3318_1_688

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1009 :
    Nat :=
  Nat.add ec9403_3318_1_897 ec9403_3318_1_800

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1014 :
    Nat :=
  ec9403_3318_1_20 ec9403_3318_1_1009

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1017 :
    Nat :=
  Nat.add ec9403_3318_1_858 ec9403_3318_1_864

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1025 :
    Nat :=
  Nat.add ec9403_3318_1_850 ec9403_3318_1_893

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1037 :
    Nat :=
  Nat.add ec9403_3318_1_872 ec9403_3318_1_919

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1055 :
    Nat :=
  Nat.add ec9403_3318_1_922 ec9403_3318_1_923

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1089 :
    Nat :=
  Nat.add ec9403_3318_1_963 ec9403_3318_1_1014

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1112 :
    Nat :=
  Nat.add ec9403_3318_1_1055 ec9403_3318_1_1037

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1130 :
    Nat :=
  Nat.add ec9403_3318_1_1025 ec9403_3318_1_1089

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1137 :
    Nat :=
  Nat.add ec9403_3318_1_1074 ec9403_3318_1_1088

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1157 :
    Nat :=
  Nat.add ec9403_3318_1_1017 ec9403_3318_1_1130

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1178 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_979 I A C H) (Nat.add (nat_lit 0) ec9403_3318_1_224) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_979 I A C H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_605 I A C H) (nat_lit 0) ec9403_3318_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_979 I A C H)) (ec9403_3318_1_983 I A C H ec9403_3318_1_23 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_844 I A C H) (ec9403_3318_1_977 I A C H)) (ec9403_3318_1_818 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1182 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_493 ec9403_3318_1_667 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec9403_3318_1_493) (Nat.mul n_1 ec9403_3318_1_667) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1172 I A ec_h2 C n H ec9403_3318_1_493 ec9403_3318_1_667

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1187 :
    Nat :=
  Nat.add ec9403_3318_1_1112 ec9403_3318_1_1137

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1192 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_472 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632 (Nat.add ec9403_3318_1_354 ec9403_3318_1_466) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_472 (nat_lit 0) (ec9403_3318_1_130 ec9403_3318_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec9403_3318_1_684) (ec9403_3318_1_683 ec9403_3318_1_52 ec9403_3318_1_472 ec9403_3318_1_292 ec9403_3318_1_688) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_3318_1_684 ec9403_3318_1_354 ec9403_3318_1_466 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_3318_1_684 ec9403_3318_1_230 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec9403_3318_1_684 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec9403_3318_1_684) (ec9403_3318_1_690 (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec9403_3318_1_971) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_3318_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec9403_3318_1_125) ec9403_3318_1_472 ec9403_3318_1_269 ec9403_3318_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_3318_1_684 ec9403_3318_1_125 ec9403_3318_1_154 (nat_lit 10) (ec9403_3318_1_683 (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec9403_3318_1_971)) (ec9403_3318_1_690 ec9403_3318_1_52 ec9403_3318_1_472 ec9403_3318_1_292 ec9403_3318_1_688) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9403_3318_1_472 ec9403_3318_1_125 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1193 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_3318_1_472) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec9403_3318_1_472 n (ec9403_3318_1_219 I A ec_h0 ec_h2 C n H h) ec9403_3318_1_1192

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1194 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_472 n ec9403_3318_1_1192 (ec9403_3318_1_219 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1196 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true n (ec9403_3318_1_147 I A C) (ec9403_3318_1_266 I A ec_h0 ec_h2 C n H h) (ec9403_3318_1_1194 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1197 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_147 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec9403_3318_1_147 I A C) (ec9403_3318_1_1194 I A ec_h0 ec_h2 C n H h) (ec9403_3318_1_266 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1199 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec9403_3318_1_560 I A C H).1 ((ec9403_3318_1_454 I A C).1 (ec9403_3318_1_1197 I A ec_h0 ec_h2 C n H h)) (ec9403_3318_1_465 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1200 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_521 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec9403_3318_1_582 I A C H).2.2.2.2.2.2.1 ((ec9403_3318_1_554 I A C H).1 ((ec9403_3318_1_453 I A C).1 (ec9403_3318_1_1197 I A ec_h0 ec_h2 C n H h)) (ec9403_3318_1_465 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1201 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_520 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ (ec9403_3318_1_580 I A C H).2.2.2.2.2.2.1 (ec9403_3318_1_1199 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1210 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (ec9403_3318_1_602 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_447 ec9403_3318_1_295) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1142 I A ec_h2 C H ec9403_3318_1_295 (ec9403_3318_1_602 I A C H) (ec9403_3318_1_1076 I A ec_h2 C H) (ec9403_3318_1_1207 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1217 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (ec9403_3318_1_605 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_447 ec9403_3318_1_169) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1142 I A ec_h2 C H ec9403_3318_1_169 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_1027 I A ec_h2 C H) (ec9403_3318_1_1213 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1238 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4398046511224) ec9403_3318_1_447 (Nat.add (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 8) ec9403_3318_1_530) ec9403_3318_1_581)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) s → @LE.le.{0} Real Real.instLE (ec9403_3318_1_602 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec9403_3318_1_605 I A C H)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H) (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) (ec9403_3318_1_602 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec9403_3318_1_605 I A C H)) ec9403_3318_1_581 (Nat.mul (nat_lit 8) ec9403_3318_1_530) (ec9403_3318_1_1210 I A ec_h2 C H) (ec9403_3318_1_1148 I A ec_h2 C H (ec9403_3318_1_605 I A C H) ec9403_3318_1_530 (nat_lit 8) (ec9403_3318_1_1144 I A ec_h2 C H ec9403_3318_1_169 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_1027 I A ec_h2 C H) (ec9403_3318_1_1213 I A ec_h2 C H)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1239 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4398046511224) ec9403_3318_1_447 (Nat.add (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 8) ec9403_3318_1_530) ec9403_3318_1_581)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) s → @LE.le.{0} Real Real.instLE (ec9403_3318_1_602 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec9403_3318_1_605 I A C H)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1238 I A ec_h2 C H (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1240 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) s → @LE.le.{0} Real Real.instLE (ec9403_3318_1_602 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec9403_3318_1_605 I A C H)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1239 I A ec_h2 C H (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1241 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (Nat.add ec9403_3318_1_1085 ec9403_3318_1_1090) Bool.true → @LE.le.{0} Real Real.instLE (ec9403_3318_1_602 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec9403_3318_1_605 I A C H)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1240 I A ec_h2 C H Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1242 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_915 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_881 ec9403_3318_1_915) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_881 ec9403_3318_1_915 Bool.false Bool.false (ec9403_3318_1_1119 I A C n H ec9403_3318_1_874 Bool.false (nat_lit 255) (ec9403_3318_1_1123 I A C n H ec9403_3318_1_493 ec9403_3318_1_68 ec9403_3318_1_609 ec9403_3318_1_757 (ec9403_3318_1_1232 I A C n H) (ec9403_3318_1_1114 I A C n H ec9403_3318_1_527 ec9403_3318_1_68 (ec9403_3318_1_1108 I A C n H) (ec9403_3318_1_1117 I A C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1243 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_885) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_885 Bool.false (nat_lit 255) (ec9403_3318_1_1120 I A C n H (ec9403_3318_1_63 n) (ec9403_3318_1_235 I A C) ec9403_3318_1_731 ec9403_3318_1_680 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_496 (ec9403_3318_1_63 n) (ec9403_3318_1_1100 I A C H) (ec9403_3318_1_1206 I A C n H)) (ec9403_3318_1_1219 I A C n H) (ec9403_3318_1_1196 I A ec_h0 ec_h2 C n H h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1244 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H)) (Nat.add ec9403_3318_1_546 ec9403_3318_1_513) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1146 I A ec_h2 C H (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H) ec9403_3318_1_546 ec9403_3318_1_513 (ec9403_3318_1_1142 I A ec_h2 C H ec9403_3318_1_208 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1069 I A ec_h2 C H) (ec9403_3318_1_1211 I A ec_h2 C H)) (ec9403_3318_1_1142 I A ec_h2 C H ec9403_3318_1_105 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_912 I A ec_h2 C H) (ec9403_3318_1_1218 I A ec_h2 C H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1245 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H)) (Nat.add ec9403_3318_1_537 ec9403_3318_1_537) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1146 I A ec_h2 C H (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H) ec9403_3318_1_537 ec9403_3318_1_537 (ec9403_3318_1_1217 I A ec_h2 C H) (ec9403_3318_1_1217 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1248 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_3318_1_131 ec9403_3318_1_70)) (Nat.add ec9403_3318_1_763 ec9403_3318_1_583) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1122 I A C n H ec9403_3318_1_131 ec9403_3318_1_70 ec9403_3318_1_763 ec9403_3318_1_583 (ec9403_3318_1_1127 I A C n H ec9403_3318_1_68 ec9403_3318_1_753 (nat_lit 1) (ec9403_3318_1_1115 I A C n H ec9403_3318_1_527 ec9403_3318_1_68 (ec9403_3318_1_1108 I A C n H) (ec9403_3318_1_1117 I A C n H))) (ec9403_3318_1_1115 I A C n H (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19088)) (ec9403_3318_1_1234 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1249 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real (ec9403_3318_1_541 I A C) (ec9403_3318_1_300 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_713 ec9403_3318_1_695) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1125 I A C n H (ec9403_3318_1_541 I A C) (ec9403_3318_1_300 I A C) ec9403_3318_1_713 ec9403_3318_1_695 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_438 (ec9403_3318_1_541 I A C) (ec9403_3318_1_1070 I A C H) (ec9403_3318_1_1212 I A C n H)) (ec9403_3318_1_1126 I A C n H (ec9403_3318_1_235 I A C) ec9403_3318_1_680 (nat_lit 10) (ec9403_3318_1_1219 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1250 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_713 ec9403_3318_1_695) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1249 I A C n H (ec9403_3318_1_461 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1254 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1033 I A ec_h2 C H) (Nat.add ec9403_3318_1_417 ec9403_3318_1_737) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1036 I A ec_h2 C H ec9403_3318_1_417 ec9403_3318_1_737 Bool.false Bool.false (ec9403_3318_1_1038 I A ec_h2 C H (ec9403_3318_1_121 A ec_h2) (nat_lit 0) ec9403_3318_1_395 (ec9403_3318_1_1034 I A ec_h2 C H) (ec9403_3318_1_1032 I A ec_h2 C H ec9403_3318_1_87 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1019 I A ec_h2 C H) (ec9403_3318_1_1031 I A ec_h2 C H)) (ec9403_3318_1_78 A ec_h2)) (ec9403_3318_1_1036 I A ec_h2 C H ec9403_3318_1_402 ec9403_3318_1_637 Bool.false Bool.false (ec9403_3318_1_1038 I A ec_h2 C H (ec9403_3318_1_835 I A C H) (nat_lit 0) ec9403_3318_1_308 (ec9403_3318_1_1034 I A ec_h2 C H) (ec9403_3318_1_1032 I A ec_h2 C H ec9403_3318_1_23 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_878 I A ec_h2 C H) (ec9403_3318_1_1151 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) (ec9403_3318_1_349 ec9403_3318_1_672) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_835 I A C H) (nat_lit 0) (ec9403_3318_1_124 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_3318_1_979 I A C H)) (ec9403_3318_1_978 I A C H (nat_lit 1) (ec9403_3318_1_835 I A C H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_3318_1_1106 I A C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_992 I A C H ec9403_3318_1_672 Bool.false Bool.false (ec9403_3318_1_1178 I A ec_h0 ec_h2 C n H h) (ec9403_3318_1_992 I A C H ec9403_3318_1_561 Bool.false Bool.false (ec9403_3318_1_1178 I A ec_h0 ec_h2 C n H h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_979 I A C H) (ec9403_3318_1_811 I A C H) (ec9403_3318_1_835 I A C H) ec9403_3318_1_471 ec9403_3318_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_979 I A C H) (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H) ec9403_3318_1_261 ec9403_3318_1_261 (ec9403_3318_1_1107 I A C H) (ec9403_3318_1_1107 I A C H)) (ec9403_3318_1_983 I A C H (nat_lit 1) (ec9403_3318_1_835 I A C H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_3318_1_1106 I A C H)) (ec9403_3318_1_815 I A C H)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_1033 I A ec_h2 C H) (ec9403_3318_1_853 I A ec_h2 C H) (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_532 ec9403_3318_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_1033 I A ec_h2 C H) (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H) ec9403_3318_1_392 ec9403_3318_1_330 (ec9403_3318_1_1029 I A ec_h2 C H ec9403_3318_1_87 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1019 I A ec_h2 C H) (ec9403_3318_1_1031 I A ec_h2 C H)) (ec9403_3318_1_1029 I A ec_h2 C H ec9403_3318_1_23 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_878 I A ec_h2 C H) (ec9403_3318_1_1151 I A ec_h2 C H))) (ec9403_3318_1_1032 I A ec_h2 C H (nat_lit 1) (ec9403_3318_1_866 I A ec_h2 C H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_3318_1_1186 I A ec_h2 C H)) (ec9403_3318_1_852 I A ec_h2 C H)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1255 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_541 I A C) (ec9403_3318_1_7 H)) (Nat.add ec9403_3318_1_714 ec9403_3318_1_668) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1124 I A C n H (ec9403_3318_1_541 I A C) (ec9403_3318_1_7 H) ec9403_3318_1_714 ec9403_3318_1_668 (ec9403_3318_1_1114 I A C n H ec9403_3318_1_438 (ec9403_3318_1_541 I A C) (ec9403_3318_1_1070 I A C H) (ec9403_3318_1_1212 I A C n H)) (ec9403_3318_1_1114 I A C n H ec9403_3318_1_323 (ec9403_3318_1_7 H) (ec9403_3318_1_988 I A C H) (ec9403_3318_1_1220 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1256 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_889 ec9403_3318_1_970) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_889 ec9403_3318_1_970 Bool.false Bool.false (ec9403_3318_1_1243 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1257 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 127)) ec9403_3318_1_876) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_876 Bool.false (nat_lit 127) (ec9403_3318_1_1250 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1258 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_73 ec9403_3318_1_748 → @Eq.{1} Real ec9403_3318_1_73 ec9403_3318_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_870 ec9403_3318_1_748) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1123 I A C n H ec9403_3318_1_339 ec9403_3318_1_73 ec9403_3318_1_870 ec9403_3318_1_748 (ec9403_3318_1_1248 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1259 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @LT.lt.{0} Real Real.instLT ec9403_3318_1_178 (ec9403_3318_1_602 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_485 ec9403_3318_1_581) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1149 I A ec_h2 C H ec9403_3318_1_178 (ec9403_3318_1_602 I A C H) ec9403_3318_1_485 ec9403_3318_1_581 (ec9403_3318_1_1148 I A ec_h2 C H ec9403_3318_1_125 ec9403_3318_1_463 (nat_lit 549755813888) (ec9403_3318_1_1144 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4398046511224)) (ec9403_3318_1_1224 I A ec_h2 C H))) (ec9403_3318_1_1210 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1264 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_3318_1_7 H)) ec9403_3318_1_708 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H))) (Nat.add ec9403_3318_1_698 ec9403_3318_1_708) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1176 I A ec_h2 C n H (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H) ec9403_3318_1_698 ec9403_3318_1_708 (ec9403_3318_1_1252 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1265 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_773 n) (Nat.add ec9403_3318_1_535 ec9403_3318_1_569) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_773 n) ec9403_3318_1_535 ec9403_3318_1_569 Bool.false Bool.false (ec9403_3318_1_788 n ec9403_3318_1_175 ec9403_3318_1_514 ec9403_3318_1_313 ec9403_3318_1_371 (ec9403_3318_1_779 n ec9403_3318_1_125 ec9403_3318_1_251 (nat_lit 425) (ec9403_3318_1_777 n (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec9403_3318_1_1082 n))) (ec9403_3318_1_787 n ec9403_3318_1_488 ec9403_3318_1_310 (nat_lit 128) (ec9403_3318_1_771 n ec9403_3318_1_16 ec9403_3318_1_488 ec9403_3318_1_331 (ec9403_3318_1_1010 n))) (ec9403_3318_1_246 ec9403_3318_1_728 (Nat.add ec9403_3318_1_552 ec9403_3318_1_570) ec9403_3318_1_175 ec9403_3318_1_514 ec9403_3318_1_294 (Nat.mul (nat_lit 128) ec9403_3318_1_326) (ec9403_3318_1_798 ec9403_3318_1_125 ec9403_3318_1_241 (nat_lit 425) (ec9403_3318_1_778 (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec9403_3318_1_1084)) (ec9403_3318_1_794 ec9403_3318_1_488 ec9403_3318_1_326 (nat_lit 128) (ec9403_3318_1_784 ec9403_3318_1_16 ec9403_3318_1_488 ec9403_3318_1_331 ec9403_3318_1_1015)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_3318_1_785 ec9403_3318_1_552 ec9403_3318_1_570 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_3318_1_785 ec9403_3318_1_175 ec9403_3318_1_117 ec9403_3318_1_313 ec9403_3318_1_419 (ec9403_3318_1_794 ec9403_3318_1_125 ec9403_3318_1_251 (nat_lit 425) (ec9403_3318_1_784 (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec9403_3318_1_1084)) (ec9403_3318_1_798 ec9403_3318_1_73 ec9403_3318_1_386 (nat_lit 128) (ec9403_3318_1_778 ec9403_3318_1_100 ec9403_3318_1_73 ec9403_3318_1_651 ec9403_3318_1_782)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 (Nat.add ec9403_3318_1_625 ec9403_3318_1_859) ec9403_3318_1_175 ec9403_3318_1_117 (Nat.mul (nat_lit 425) ec9403_3318_1_403) (Nat.mul (nat_lit 128) ec9403_3318_1_427) (ec9403_3318_1_772 ec9403_3318_1_125 ec9403_3318_1_403 (nat_lit 425) (ec9403_3318_1_765 ec9403_3318_1_36 ec9403_3318_1_125 ec9403_3318_1_228 ec9403_3318_1_1075)) (ec9403_3318_1_770 ec9403_3318_1_73 ec9403_3318_1_427 (nat_lit 128) (ec9403_3318_1_767 ec9403_3318_1_111 ec9403_3318_1_73 ec9403_3318_1_479 ec9403_3318_1_1006)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_776 ec9403_3318_1_625 ec9403_3318_1_859 Bool.false Bool.false (ec9403_3318_1_775 ec9403_3318_1_592 Bool.false (nat_lit 127) (ec9403_3318_1_774 ec9403_3318_1_125 ec9403_3318_1_68 ec9403_3318_1_372 ec9403_3318_1_450 ec9403_3318_1_1101 (ec9403_3318_1_765 ec9403_3318_1_134 ec9403_3318_1_68 ec9403_3318_1_596 ec9403_3318_1_762) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec9403_3318_1_125 ec9403_3318_1_493 ec9403_3318_1_68 ec9403_3318_1_804 ec9403_3318_1_567))) (ec9403_3318_1_776 ec9403_3318_1_578 ec9403_3318_1_742 Bool.false Bool.false (ec9403_3318_1_774 ec9403_3318_1_176 ec9403_3318_1_128 ec9403_3318_1_422 ec9403_3318_1_367 (ec9403_3318_1_770 ec9403_3318_1_125 ec9403_3318_1_372 (nat_lit 297) ec9403_3318_1_1101) (ec9403_3318_1_772 ec9403_3318_1_70 ec9403_3318_1_338 (nat_lit 128) (ec9403_3318_1_765 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec9403_3318_1_1102)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 (Nat.add ec9403_3318_1_566 ec9403_3318_1_548) ec9403_3318_1_176 ec9403_3318_1_128 (Nat.mul (nat_lit 297) ec9403_3318_1_316) (Nat.mul (nat_lit 128) ec9403_3318_1_267) (ec9403_3318_1_797 ec9403_3318_1_125 ec9403_3318_1_316 (nat_lit 297) (ec9403_3318_1_790 ec9403_3318_1_41 ec9403_3318_1_125 ec9403_3318_1_217 ec9403_3318_1_1013)) (ec9403_3318_1_796 ec9403_3318_1_70 ec9403_3318_1_267 (nat_lit 128) (ec9403_3318_1_781 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec9403_3318_1_1073)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_3318_1_783 ec9403_3318_1_566 ec9403_3318_1_548 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_3318_1_783 ec9403_3318_1_538 Bool.false (nat_lit 593) (ec9403_3318_1_793 ec9403_3318_1_125 ec9403_3318_1_493 ec9403_3318_1_299 ec9403_3318_1_399 (ec9403_3318_1_781 ec9403_3318_1_41 ec9403_3318_1_125 ec9403_3318_1_217 ec9403_3318_1_1013) (ec9403_3318_1_790 ec9403_3318_1_102 ec9403_3318_1_493 ec9403_3318_1_480 ec9403_3318_1_786) ec9403_3318_1_804)) (ec9403_3318_1_793 ec9403_3318_1_509 ec9403_3318_1_115 ec9403_3318_1_414 ec9403_3318_1_306 (ec9403_3318_1_796 ec9403_3318_1_493 ec9403_3318_1_388 (nat_lit 594) (ec9403_3318_1_781 ec9403_3318_1_102 ec9403_3318_1_493 ec9403_3318_1_480 ec9403_3318_1_786)) (ec9403_3318_1_797 ec9403_3318_1_70 ec9403_3318_1_216 (nat_lit 256) (ec9403_3318_1_790 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec9403_3318_1_1073)) ec9403_3318_1_360)))) (ec9403_3318_1_775 ec9403_3318_1_723 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_3318_1_761 ec9403_3318_1_339 ec9403_3318_1_73 ec9403_3318_1_591 ec9403_3318_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec9403_3318_1_761 ec9403_3318_1_131 ec9403_3318_1_70 ec9403_3318_1_469 ec9403_3318_1_343 (ec9403_3318_1_770 ec9403_3318_1_68 ec9403_3318_1_442 (nat_lit 1) (ec9403_3318_1_767 ec9403_3318_1_134 ec9403_3318_1_68 ec9403_3318_1_596 ec9403_3318_1_762)) (ec9403_3318_1_767 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec9403_3318_1_1102)) (ec9403_3318_1_765 ec9403_3318_1_111 ec9403_3318_1_73 ec9403_3318_1_479 ec9403_3318_1_1006) ec9403_3318_1_355)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_3318_1_785 ec9403_3318_1_534 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_3318_1_785 ec9403_3318_1_73 ec9403_3318_1_488 ec9403_3318_1_397 ec9403_3318_1_310 (ec9403_3318_1_784 ec9403_3318_1_100 ec9403_3318_1_73 ec9403_3318_1_651 ec9403_3318_1_782) (ec9403_3318_1_778 ec9403_3318_1_16 ec9403_3318_1_488 ec9403_3318_1_331 ec9403_3318_1_1015) ec9403_3318_1_544))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_773 n) ec9403_3318_1_536 Bool.false (nat_lit 127) (ec9403_3318_1_788 n ec9403_3318_1_488 (ec9403_3318_1_63 n) ec9403_3318_1_326 ec9403_3318_1_386 (ec9403_3318_1_777 n ec9403_3318_1_16 ec9403_3318_1_488 ec9403_3318_1_331 (ec9403_3318_1_1010 n)) (ec9403_3318_1_771 n ec9403_3318_1_100 (ec9403_3318_1_63 n) ec9403_3318_1_651 (ec9403_3318_1_768 n)) (ec9403_3318_1_1193 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1268 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_887 ec9403_3318_1_918) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_887 ec9403_3318_1_918 Bool.false Bool.false (ec9403_3318_1_1257 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1276 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (ec9403_3318_1_964 I A ec_h2 C H) ec9403_3318_1_766 → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_626 I A C H) (ec9403_3318_1_964 I A ec_h2 C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_676 ec9403_3318_1_766) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1169 I A ec_h2 C n H (ec9403_3318_1_626 I A C H) (ec9403_3318_1_964 I A ec_h2 C H) ec9403_3318_1_676 ec9403_3318_1_766 (ec9403_3318_1_1262 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1277 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_175 (ec9403_3318_1_83 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_246 (ec9403_3318_1_722 n) (Nat.add ec9403_3318_1_535 ec9403_3318_1_569) ec9403_3318_1_175 (ec9403_3318_1_83 n) ec9403_3318_1_294 (Nat.mul (nat_lit 128) ec9403_3318_1_397) (ec9403_3318_1_787 n ec9403_3318_1_125 ec9403_3318_1_241 (nat_lit 425) (ec9403_3318_1_771 n (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec9403_3318_1_1082 n))) (ec9403_3318_1_779 n (ec9403_3318_1_63 n) ec9403_3318_1_397 (nat_lit 128) (ec9403_3318_1_777 n ec9403_3318_1_100 (ec9403_3318_1_63 n) ec9403_3318_1_651 (ec9403_3318_1_768 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1265 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1278 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_866 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) (ec9403_3318_1_434 ec9403_3318_1_737) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_866 I A ec_h2 C H) (nat_lit 0) ec9403_3318_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_3318_1_1033 I A ec_h2 C H)) (ec9403_3318_1_1029 I A ec_h2 C H (nat_lit 1) (ec9403_3318_1_866 I A ec_h2 C H) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_3318_1_1186 I A ec_h2 C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1254 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1279 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_924 I A ec_h2 C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_600 ec9403_3318_1_756) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1145 I A ec_h2 C H (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_924 I A ec_h2 C H) ec9403_3318_1_600 ec9403_3318_1_756 (ec9403_3318_1_1144 I A ec_h2 C H ec9403_3318_1_363 (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_1094 I A ec_h2 C H) (ec9403_3318_1_1204 I A ec_h2 C H)) (ec9403_3318_1_1146 I A ec_h2 C H (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_614 ec9403_3318_1_476 (ec9403_3318_1_1203 I A ec_h2 C H) (ec9403_3318_1_1227 I A ec_h2 C H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1280 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_600 ec9403_3318_1_756) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1279 I A ec_h2 C H (ec9403_3318_1_925 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1284 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec9403_3318_1_493) (Nat.mul (nat_lit 1) ec9403_3318_1_667) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1182 I A ec_h2 C n H (nat_lit 1) (ec9403_3318_1_1270 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1285 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec9403_3318_1_493) (Nat.mul (nat_lit 2) ec9403_3318_1_667) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1182 I A ec_h2 C n H (nat_lit 2) (ec9403_3318_1_1270 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1286 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9403_3318_1_493)) (Nat.mul (nat_lit 594) ec9403_3318_1_664) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1175 I A ec_h2 C n H ec9403_3318_1_493 ec9403_3318_1_664 (nat_lit 594) (ec9403_3318_1_1271 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1287 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_706 I A C n) (Nat.add ec9403_3318_1_396 ec9403_3318_1_419) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_711 I A C n ec9403_3318_1_175 (ec9403_3318_1_83 n) ec9403_3318_1_396 ec9403_3318_1_419 (ec9403_3318_1_712 I A C n ec9403_3318_1_125 ec9403_3318_1_326 (nat_lit 425) (ec9403_3318_1_703 I A C n ec9403_3318_1_16 ec9403_3318_1_125 (ec9403_3318_1_406 I A C) (ec9403_3318_1_985 I A C n))) (ec9403_3318_1_709 I A C n (ec9403_3318_1_63 n) ec9403_3318_1_386 (nat_lit 128) (ec9403_3318_1_704 I A C n ec9403_3318_1_100 (ec9403_3318_1_63 n) (ec9403_3318_1_528 I A C) (ec9403_3318_1_702 I A C n))) (ec9403_3318_1_1277 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1293 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_68 ec9403_3318_1_807 → @Eq.{1} Real ec9403_3318_1_68 ec9403_3318_1_493 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_664 ec9403_3318_1_807) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H ec9403_3318_1_493 ec9403_3318_1_68 ec9403_3318_1_664 ec9403_3318_1_807 (ec9403_3318_1_1271 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1295 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_706 I A C n) ec9403_3318_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_706 I A C n) (Nat.add ec9403_3318_1_576 ec9403_3318_1_545) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_706 I A C n) ec9403_3318_1_576 ec9403_3318_1_545 Bool.false Bool.false (ec9403_3318_1_1287 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1296 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real (ec9403_3318_1_542 I A C) (ec9403_3318_1_344 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_696 ec9403_3318_1_654) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1123 I A C n H (ec9403_3318_1_344 I A C) (ec9403_3318_1_542 I A C) ec9403_3318_1_696 ec9403_3318_1_654 (ec9403_3318_1_1127 I A C n H (ec9403_3318_1_235 I A C) ec9403_3318_1_675 (nat_lit 12) (ec9403_3318_1_1115 I A C n H ec9403_3318_1_378 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1001 I A C H) (ec9403_3318_1_1216 I A C n H))) (ec9403_3318_1_1114 I A C n H ec9403_3318_1_260 (ec9403_3318_1_542 I A C) (ec9403_3318_1_886 I A C H) (ec9403_3318_1_1223 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1301 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_696 ec9403_3318_1_654) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1296 I A C n H (ec9403_3318_1_460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1305 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H))) (Nat.add ec9403_3318_1_649 ec9403_3318_1_669) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1122 I A C n H (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H) ec9403_3318_1_649 ec9403_3318_1_669 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_260 (ec9403_3318_1_542 I A C) (ec9403_3318_1_886 I A C H) (ec9403_3318_1_1223 I A C n H)) (ec9403_3318_1_1115 I A C n H ec9403_3318_1_323 (ec9403_3318_1_7 H) (ec9403_3318_1_988 I A C H) (ec9403_3318_1_1220 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1310 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_73 ec9403_3318_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_870 ec9403_3318_1_748) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1258 I A C n H (ec9403_3318_1_1114 I A C n H ec9403_3318_1_515 ec9403_3318_1_73 (ec9403_3318_1_1104 I A C n H) (ec9403_3318_1_1198 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1311 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_870 ec9403_3318_1_748) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1310 I A C n H ec9403_3318_1_355

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1312 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ (nat_lit 2)) ec9403_3318_1_868) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1150 I A ec_h2 C H ec9403_3318_1_868 Bool.false (nat_lit 2) (ec9403_3318_1_1280 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1314 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_624 I A C H) ec9403_3318_1_501) (Nat.add ec9403_3318_1_699 ec9403_3318_1_633) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1124 I A C n H (ec9403_3318_1_624 I A C H) ec9403_3318_1_501 ec9403_3318_1_699 ec9403_3318_1_633 (ec9403_3318_1_1114 I A C n H ec9403_3318_1_411 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_1022 I A C H) (ec9403_3318_1_1214 I A C n H)) (ec9403_3318_1_1126 I A C n H ec9403_3318_1_493 ec9403_3318_1_617 (nat_lit 3) (ec9403_3318_1_1233 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1315 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 127)) ec9403_3318_1_861) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_861 Bool.false (nat_lit 127) (ec9403_3318_1_1301 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1319 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (ec9403_3318_1_7 H) ec9403_3318_1_710 → @LE.le.{0} Real Real.instLE ec9403_3318_1_200 (ec9403_3318_1_7 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_656 ec9403_3318_1_710) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1173 I A ec_h2 C n H ec9403_3318_1_200 (ec9403_3318_1_7 H) ec9403_3318_1_656 ec9403_3318_1_710 (ec9403_3318_1_1283 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1321 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (ec9403_3318_1_626 I A C H) ec9403_3318_1_643 → @Eq.{1} Real (ec9403_3318_1_626 I A C H) (ec9403_3318_1_585 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_847 ec9403_3318_1_643) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1123 I A C n H (ec9403_3318_1_585 I A C H) (ec9403_3318_1_626 I A C H) ec9403_3318_1_847 ec9403_3318_1_643 (ec9403_3318_1_1305 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1322 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125) (Nat.add ec9403_3318_1_494 ec9403_3318_1_476) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1146 I A ec_h2 C H (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_494 ec9403_3318_1_476 (ec9403_3318_1_1142 I A ec_h2 C H ec9403_3318_1_2 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_324 (ec9403_3318_1_1222 I A ec_h2 C H)) (ec9403_3318_1_1227 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1323 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_999) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_999 Bool.false (nat_lit 255) (ec9403_3318_1_1311 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1324 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) (Nat.add (nat_lit 0) ec9403_3318_1_308) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_1061 I A ec_h2 C H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_866 I A ec_h2 C H) (nat_lit 0) ec9403_3318_1_308 (ec9403_3318_1_1067 I A ec_h2 C H) (ec9403_3318_1_1058 I A ec_h2 C H ec9403_3318_1_23 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_333 (ec9403_3318_1_1159 I A ec_h2 C H)) (ec9403_3318_1_1278 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1326 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) ec9403_3318_1_851 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_875 ec9403_3318_1_851) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1147 I A ec_h2 C H ec9403_3318_1_875 ec9403_3318_1_851 Bool.false Bool.false (ec9403_3318_1_1312 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1327 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) ec9403_3318_1_719 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) (Nat.add ec9403_3318_1_402 ec9403_3318_1_719) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1068 I A ec_h2 C H ec9403_3318_1_402 ec9403_3318_1_719 Bool.false Bool.true (ec9403_3318_1_1324 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1332 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_1044 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_867 ec9403_3318_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_867 ec9403_3318_1_1044 Bool.false Bool.false (ec9403_3318_1_1315 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1334 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE (ec9403_3318_1_184 A ec_h2) (ec9403_3318_1_63 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_755 ec9403_3318_1_750) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1173 I A ec_h2 C n H (ec9403_3318_1_184 A ec_h2) (ec9403_3318_1_63 n) ec9403_3318_1_755 ec9403_3318_1_750 (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_484 (ec9403_3318_1_184 A ec_h2) (ec9403_3318_1_1086 I A C n H) (ec9403_3318_1_1221 I A ec_h2 C n H)) (ec9403_3318_1_1230 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1335 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_1041 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1000 ec9403_3318_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_1000 ec9403_3318_1_1041 Bool.false Bool.false (ec9403_3318_1_1323 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1336 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_706 I A C n) (Nat.add ec9403_3318_1_576 ec9403_3318_1_545) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1295 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_706 I A C n) ec9403_3318_1_508 Bool.false (nat_lit 127) (ec9403_3318_1_711 I A C n (ec9403_3318_1_63 n) (ec9403_3318_1_235 I A C) ec9403_3318_1_397 ec9403_3318_1_241 (ec9403_3318_1_703 I A C n ec9403_3318_1_100 (ec9403_3318_1_63 n) (ec9403_3318_1_528 I A C) (ec9403_3318_1_702 I A C n)) (ec9403_3318_1_704 I A C n (nat_lit 1) (ec9403_3318_1_235 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec9403_3318_1_1035 I A C n)) (ec9403_3318_1_1196 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1337 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_68 ec9403_3318_1_493 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_664 ec9403_3318_1_807) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1293 I A ec_h2 C n H (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_573 ec9403_3318_1_68 (ec9403_3318_1_1153 I A ec_h2 C n H) (ec9403_3318_1_1167 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1338 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_664 ec9403_3318_1_807) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1337 I A ec_h2 C n H (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1343 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_175 (ec9403_3318_1_340 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_246 (ec9403_3318_1_642 I A C n) (Nat.add ec9403_3318_1_576 ec9403_3318_1_545) ec9403_3318_1_175 (ec9403_3318_1_340 I A C) (Nat.mul (nat_lit 425) ec9403_3318_1_310) (Nat.mul (nat_lit 128) ec9403_3318_1_251) (ec9403_3318_1_709 I A C n ec9403_3318_1_125 ec9403_3318_1_310 (nat_lit 425) (ec9403_3318_1_704 I A C n ec9403_3318_1_16 ec9403_3318_1_125 (ec9403_3318_1_406 I A C) (ec9403_3318_1_985 I A C n))) (ec9403_3318_1_712 I A C n (ec9403_3318_1_235 I A C) ec9403_3318_1_251 (nat_lit 128) (ec9403_3318_1_703 I A C n (nat_lit 1) (ec9403_3318_1_235 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec9403_3318_1_1035 I A C n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1336 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1345 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 2815)) ec9403_3318_1_917) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_917 Bool.false (nat_lit 2815) (ec9403_3318_1_1338 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1346 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_493 ec9403_3318_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_597 ec9403_3318_1_617) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1123 I A C n H ec9403_3318_1_125 ec9403_3318_1_493 ec9403_3318_1_597 ec9403_3318_1_617 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_21 ec9403_3318_1_125 ec9403_3318_1_226 (ec9403_3318_1_1231 I A C n H)) (ec9403_3318_1_1233 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1347 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_597 ec9403_3318_1_617) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1346 I A C n H ec9403_3318_1_607

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1348 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real (ec9403_3318_1_624 I A C H) (ec9403_3318_1_589 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_700 ec9403_3318_1_869) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1125 I A C n H (ec9403_3318_1_624 I A C H) (ec9403_3318_1_589 I A C H) ec9403_3318_1_700 ec9403_3318_1_869 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_411 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_1022 I A C H) (ec9403_3318_1_1214 I A C n H)) (ec9403_3318_1_1255 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1349 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_883 I A ec_h2 C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_615 ec9403_3318_1_682) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1145 I A ec_h2 C H (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_883 I A ec_h2 C H) ec9403_3318_1_615 ec9403_3318_1_682 (ec9403_3318_1_1144 I A ec_h2 C H ec9403_3318_1_431 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_1113 I A ec_h2 C H) (ec9403_3318_1_1141 I A ec_h2 C H)) (ec9403_3318_1_1322 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1350 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_615 ec9403_3318_1_682) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1349 I A ec_h2 C H (ec9403_3318_1_884 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1351 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE ec9403_3318_1_488 (ec9403_3318_1_63 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_730 ec9403_3318_1_750) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1173 I A ec_h2 C n H ec9403_3318_1_488 (ec9403_3318_1_63 n) ec9403_3318_1_730 ec9403_3318_1_750 (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_435 ec9403_3318_1_488 (ec9403_3318_1_1042 I A C H) (ec9403_3318_1_1229 I A ec_h2 C n H)) (ec9403_3318_1_1230 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1353 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) (Nat.add ec9403_3318_1_303 ec9403_3318_1_390) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_825 I A C) ec9403_3318_1_175 (ec9403_3318_1_340 I A C) ec9403_3318_1_303 ec9403_3318_1_390 (ec9403_3318_1_832 I A C ec9403_3318_1_125 ec9403_3318_1_213 (nat_lit 425) (ec9403_3318_1_826 I A C (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632)) (ec9403_3318_1_1092 I A C))) (ec9403_3318_1_831 I A C (ec9403_3318_1_235 I A C) ec9403_3318_1_337 (nat_lit 128) (ec9403_3318_1_822 I A C ec9403_3318_1_11 (ec9403_3318_1_235 I A C) ec9403_3318_1_297 (ec9403_3318_1_1039 I A C))) (ec9403_3318_1_1343 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1354 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) (Nat.add ec9403_3318_1_309 ec9403_3318_1_394) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_819 I A C) ec9403_3318_1_175 (ec9403_3318_1_340 I A C) ec9403_3318_1_309 ec9403_3318_1_394 (ec9403_3318_1_834 I A C ec9403_3318_1_125 ec9403_3318_1_237 (nat_lit 425) (ec9403_3318_1_816 I A C (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27056)) (ec9403_3318_1_1093 I A C))) (ec9403_3318_1_833 I A C (ec9403_3318_1_235 I A C) ec9403_3318_1_287 (nat_lit 128) (ec9403_3318_1_817 I A C ec9403_3318_1_15 (ec9403_3318_1_235 I A C) ec9403_3318_1_336 (ec9403_3318_1_1040 I A C))) (ec9403_3318_1_1343 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1355 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) (Nat.mul (Nat.succ (nat_lit 11)) ec9403_3318_1_526) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_830 I A C ec9403_3318_1_526 Bool.false (nat_lit 11) (ec9403_3318_1_1354 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1356 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) (Nat.mul (Nat.succ (nat_lit 9)) ec9403_3318_1_523) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_829 I A C ec9403_3318_1_523 Bool.false (nat_lit 9) (ec9403_3318_1_1353 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1357 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_923 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_922 ec9403_3318_1_923) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_922 ec9403_3318_1_923 Bool.false Bool.false (ec9403_3318_1_1345 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1358 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 465)) ec9403_3318_1_813) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_813 Bool.false (nat_lit 465) (ec9403_3318_1_1347 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1359 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) ec9403_3318_1_586 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) (Nat.add ec9403_3318_1_565 ec9403_3318_1_586) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_825 I A C) ec9403_3318_1_565 ec9403_3318_1_586 Bool.false Bool.false (ec9403_3318_1_1356 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1360 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) ec9403_3318_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) (Nat.add ec9403_3318_1_564 ec9403_3318_1_587) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_819 I A C) ec9403_3318_1_564 ec9403_3318_1_587 Bool.false Bool.false (ec9403_3318_1_1355 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1361 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (ec9403_3318_1_835 I A C H) (ec9403_3318_1_811 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_503 ec9403_3318_1_745) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1145 I A ec_h2 C H (ec9403_3318_1_835 I A C H) (ec9403_3318_1_811 I A C H) ec9403_3318_1_503 ec9403_3318_1_745 (ec9403_3318_1_1144 I A ec_h2 C H ec9403_3318_1_105 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_912 I A ec_h2 C H) (ec9403_3318_1_1218 I A ec_h2 C H)) (ec9403_3318_1_1245 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1362 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ (nat_lit 3)) ec9403_3318_1_843) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1150 I A ec_h2 C H ec9403_3318_1_843 Bool.false (nat_lit 3) (ec9403_3318_1_1350 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1363 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_503 ec9403_3318_1_745) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1361 I A ec_h2 C H (ec9403_3318_1_815 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1364 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE (ec9403_3318_1_63 n) (ec9403_3318_1_235 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_746 ec9403_3318_1_716) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1173 I A ec_h2 C n H (ec9403_3318_1_63 n) (ec9403_3318_1_235 I A C) ec9403_3318_1_746 ec9403_3318_1_716 (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_470 (ec9403_3318_1_63 n) (ec9403_3318_1_1072 I A C H) (ec9403_3318_1_1225 I A ec_h2 C n H)) (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_429 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1020 I A C H) (ec9403_3318_1_1235 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1365 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) (Nat.add ec9403_3318_1_565 ec9403_3318_1_586) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1359 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_829 I A C ec9403_3318_1_551 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_825 I A C) (ec9403_3318_1_300 I A C) (ec9403_3318_1_541 I A C) ec9403_3318_1_382 ec9403_3318_1_381 (ec9403_3318_1_832 I A C (ec9403_3318_1_235 I A C) ec9403_3318_1_335 (nat_lit 10) (ec9403_3318_1_826 I A C ec9403_3318_1_11 (ec9403_3318_1_235 I A C) ec9403_3318_1_297 (ec9403_3318_1_1039 I A C))) (ec9403_3318_1_822 I A C ec9403_3318_1_92 (ec9403_3318_1_541 I A C) (ec9403_3318_1_529 I A C) (ec9403_3318_1_820 I A C)) (ec9403_3318_1_461 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1366 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) (Nat.add ec9403_3318_1_564 ec9403_3318_1_587) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1360 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_830 I A C ec9403_3318_1_559 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_819 I A C) (ec9403_3318_1_344 I A C) (ec9403_3318_1_542 I A C) ec9403_3318_1_366 ec9403_3318_1_375 (ec9403_3318_1_834 I A C (ec9403_3318_1_235 I A C) ec9403_3318_1_329 (nat_lit 12) (ec9403_3318_1_816 I A C ec9403_3318_1_15 (ec9403_3318_1_235 I A C) ec9403_3318_1_336 (ec9403_3318_1_1040 I A C))) (ec9403_3318_1_817 I A C ec9403_3318_1_89 (ec9403_3318_1_542 I A C) (ec9403_3318_1_525 I A C) (ec9403_3318_1_827 I A C)) (ec9403_3318_1_460 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1367 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE ec9403_3318_1_509 ec9403_3318_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_634 ec9403_3318_1_594) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1120 I A C n H ec9403_3318_1_509 ec9403_3318_1_115 ec9403_3318_1_634 ec9403_3318_1_594 (ec9403_3318_1_1127 I A C n H ec9403_3318_1_493 ec9403_3318_1_609 (nat_lit 594) (ec9403_3318_1_1232 I A C n H)) (ec9403_3318_1_1126 I A C n H ec9403_3318_1_70 ec9403_3318_1_577 (nat_lit 256) (ec9403_3318_1_1114 I A C n H (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19088)) (ec9403_3318_1_1234 I A C n H)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1368 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_634 ec9403_3318_1_594) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1367 I A C n H ec9403_3318_1_360

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1369 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_700 ec9403_3318_1_869) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1348 I A C n H (ec9403_3318_1_1200 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1370 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_730 ec9403_3318_1_750) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1351 I A ec_h2 C n H (ec9403_3318_1_1193 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1371 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (ec9403_3318_1_866 I A ec_h2 C H) (ec9403_3318_1_853 I A ec_h2 C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_495 ec9403_3318_1_744) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1145 I A ec_h2 C H (ec9403_3318_1_866 I A ec_h2 C H) (ec9403_3318_1_853 I A ec_h2 C H) ec9403_3318_1_495 ec9403_3318_1_744 (ec9403_3318_1_1144 I A ec_h2 C H ec9403_3318_1_2 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_324 (ec9403_3318_1_1222 I A ec_h2 C H)) (ec9403_3318_1_1244 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1372 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ (nat_lit 3)) ec9403_3318_1_842) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1150 I A ec_h2 C H ec9403_3318_1_842 Bool.false (nat_lit 3) (ec9403_3318_1_1363 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1373 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_495 ec9403_3318_1_744) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1371 I A ec_h2 C H (ec9403_3318_1_852 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1375 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LT.lt.{0} Real Real.instLT (ec9403_3318_1_626 I A C H) (ec9403_3318_1_964 I A ec_h2 C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_676 ec9403_3318_1_766) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1276 I A ec_h2 C n H (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_511 (ec9403_3318_1_964 I A ec_h2 C H) (ec9403_3318_1_1096 I A ec_h2 C n H) (ec9403_3318_1_1215 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1376 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_926 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_821 ec9403_3318_1_926) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_821 ec9403_3318_1_926 Bool.false Bool.true (ec9403_3318_1_1368 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1377 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 127)) ec9403_3318_1_989) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_989 Bool.false (nat_lit 127) (ec9403_3318_1_1369 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1378 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_908 I A ec_h2 C H) ec9403_3318_1_512) (Nat.add ec9403_3318_1_791 ec9403_3318_1_679) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1170 I A ec_h2 C n H (ec9403_3318_1_908 I A ec_h2 C H) ec9403_3318_1_512 ec9403_3318_1_791 ec9403_3318_1_679 (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_524 (ec9403_3318_1_908 I A ec_h2 C H) (ec9403_3318_1_1128 I A ec_h2 C n H) (ec9403_3318_1_1209 I A ec_h2 C n H)) (ec9403_3318_1_1284 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1379 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ (nat_lit 3)) ec9403_3318_1_840) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1150 I A ec_h2 C H ec9403_3318_1_840 Bool.false (nat_lit 3) (ec9403_3318_1_1373 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1380 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 2815)) ec9403_3318_1_916) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_916 Bool.false (nat_lit 2815) (ec9403_3318_1_1370 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1381 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_186 (ec9403_3318_1_563 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) (Nat.add ec9403_3318_1_564 ec9403_3318_1_587) ec9403_3318_1_186 (ec9403_3318_1_563 I A C) (Nat.mul (nat_lit 1275) ec9403_3318_1_206) (Nat.mul (nat_lit 32) ec9403_3318_1_373) (ec9403_3318_1_833 I A C ec9403_3318_1_125 ec9403_3318_1_206 (nat_lit 1275) (ec9403_3318_1_817 I A C (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27056)) (ec9403_3318_1_1093 I A C))) (ec9403_3318_1_834 I A C (ec9403_3318_1_542 I A C) ec9403_3318_1_373 (nat_lit 32) (ec9403_3318_1_816 I A C ec9403_3318_1_89 (ec9403_3318_1_542 I A C) (ec9403_3318_1_525 I A C) (ec9403_3318_1_827 I A C))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1366 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1382 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_196 (ec9403_3318_1_571 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) (Nat.add ec9403_3318_1_565 ec9403_3318_1_586) ec9403_3318_1_196 (ec9403_3318_1_571 I A C) (Nat.mul (nat_lit 2125) ec9403_3318_1_247) (Nat.mul (nat_lit 64) ec9403_3318_1_385) (ec9403_3318_1_831 I A C ec9403_3318_1_125 ec9403_3318_1_247 (nat_lit 2125) (ec9403_3318_1_822 I A C (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632)) (ec9403_3318_1_1092 I A C))) (ec9403_3318_1_832 I A C (ec9403_3318_1_541 I A C) ec9403_3318_1_385 (nat_lit 64) (ec9403_3318_1_826 I A C ec9403_3318_1_92 (ec9403_3318_1_541 I A C) (ec9403_3318_1_529 I A C) (ec9403_3318_1_820 I A C))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1365 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1383 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_746 ec9403_3318_1_716) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1364 I A ec_h2 C n H (ec9403_3318_1_1196 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1385 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_887 ec9403_3318_1_918) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1268 I A C n H (ec9403_3318_1_1119 I A C n H ec9403_3318_1_910 Bool.false (nat_lit 255) (ec9403_3318_1_1123 I A C n H ec9403_3318_1_73 ec9403_3318_1_488 ec9403_3318_1_747 ec9403_3318_1_721 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_515 ec9403_3318_1_73 (ec9403_3318_1_1104 I A C n H) (ec9403_3318_1_1198 I A C n H)) (ec9403_3318_1_1114 I A C n H ec9403_3318_1_475 ec9403_3318_1_488 (ec9403_3318_1_1087 I A C H) (ec9403_3318_1_1208 I A C n H)) ec9403_3318_1_544))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1386 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_974 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_991 ec9403_3318_1_974) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_991 ec9403_3318_1_974 Bool.false Bool.false (ec9403_3318_1_1377 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1387 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) ec9403_3318_1_854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_845 ec9403_3318_1_854) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1147 I A ec_h2 C H ec9403_3318_1_845 ec9403_3318_1_854 Bool.false Bool.false (ec9403_3318_1_1379 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1388 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_755 ec9403_3318_1_750) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1334 I A ec_h2 C n H (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec9403_3318_1_121 A ec_h2) n (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ca I ec_h0 A ec_h2 C n H h) (ec9403_3318_1_78 A ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_63 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_488 (ec9403_3318_1_63 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_73 ec9403_3318_1_488 (ec9403_3318_1_257 ec9403_3318_1_584 (ec9403_3318_1_434 ec9403_3318_1_734) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_73 (nat_lit 0) ec9403_3318_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec9403_3318_1_658) (ec9403_3318_1_660 ec9403_3318_1_23 ec9403_3318_1_73 ec9403_3318_1_225 ec9403_3318_1_921) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_665 ec9403_3318_1_417 ec9403_3318_1_734 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec9403_3318_1_658 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_68 (nat_lit 0) ec9403_3318_1_395 ec9403_3318_1_663 (ec9403_3318_1_661 ec9403_3318_1_87 ec9403_3318_1_68 ec9403_3318_1_458 ec9403_3318_1_659) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_493 ec9403_3318_1_68 ec9403_3318_1_882 ec9403_3318_1_567)) (ec9403_3318_1_665 ec9403_3318_1_327 ec9403_3318_1_648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_3318_1_658 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_70 (nat_lit 0) ec9403_3318_1_210 ec9403_3318_1_663 (ec9403_3318_1_661 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec9403_3318_1_1011) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630 (Nat.add ec9403_3318_1_405 ec9403_3318_1_487) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_70 (nat_lit 0) (ec9403_3318_1_129 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec9403_3318_1_692) (ec9403_3318_1_687 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec9403_3318_1_972) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_3318_1_692 ec9403_3318_1_405 ec9403_3318_1_487 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_3318_1_692 ec9403_3318_1_305 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec9403_3318_1_692 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_493 (nat_lit 0) ec9403_3318_1_249 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec9403_3318_1_692) (ec9403_3318_1_686 ec9403_3318_1_6 ec9403_3318_1_493 ec9403_3318_1_223 ec9403_3318_1_689) ec9403_3318_1_882)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_3318_1_692 ec9403_3318_1_509 ec9403_3318_1_115 ec9403_3318_1_290 ec9403_3318_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_3318_1_692 ec9403_3318_1_493 ec9403_3318_1_220 (nat_lit 594) (ec9403_3318_1_687 ec9403_3318_1_6 ec9403_3318_1_493 ec9403_3318_1_223 ec9403_3318_1_689)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_3318_1_692 ec9403_3318_1_70 ec9403_3318_1_136 (nat_lit 256) (ec9403_3318_1_686 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec9403_3318_1_972)) ec9403_3318_1_360))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec9403_3318_1_658 ec9403_3318_1_339 ec9403_3318_1_73 ec9403_3318_1_533 ec9403_3318_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec9403_3318_1_658 ec9403_3318_1_131 ec9403_3318_1_70 ec9403_3318_1_426 ec9403_3318_1_258 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_3318_1_658 ec9403_3318_1_68 ec9403_3318_1_392 (nat_lit 1) (ec9403_3318_1_660 ec9403_3318_1_87 ec9403_3318_1_68 ec9403_3318_1_458 ec9403_3318_1_659)) (ec9403_3318_1_660 (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec9403_3318_1_1011)) (ec9403_3318_1_661 ec9403_3318_1_23 ec9403_3318_1_73 ec9403_3318_1_225 ec9403_3318_1_921) ec9403_3318_1_355)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec9403_3318_1_488 ec9403_3318_1_73 ec9403_3318_1_544)) (ec9403_3318_1_1193 I A ec_h0 ec_h2 C n H h))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1389 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_881 ec9403_3318_1_915) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1242 I A C n H (ec9403_3318_1_1119 I A C n H ec9403_3318_1_894 Bool.false (nat_lit 255) (ec9403_3318_1_1120 I A C n H ec9403_3318_1_488 (ec9403_3318_1_63 n) ec9403_3318_1_720 ec9403_3318_1_733 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_475 ec9403_3318_1_488 (ec9403_3318_1_1087 I A C H) (ec9403_3318_1_1208 I A C n H)) (ec9403_3318_1_1114 I A C n H ec9403_3318_1_496 (ec9403_3318_1_63 n) (ec9403_3318_1_1100 I A C H) (ec9403_3318_1_1206 I A C n H)) (ec9403_3318_1_1193 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1390 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 3071)) ec9403_3318_1_909) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_909 Bool.false (nat_lit 3071) (ec9403_3318_1_1383 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1391 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) (Nat.add ec9403_3318_1_402 ec9403_3318_1_719) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1327 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1068 I A ec_h2 C H ec9403_3318_1_327 ec9403_3318_1_639 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_1061 I A ec_h2 C H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_210 (ec9403_3318_1_1067 I A ec_h2 C H) (ec9403_3318_1_1058 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_3318_1_1189 I A ec_h2 C H)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_1061 I A ec_h2 C H) (ec9403_3318_1_883 I A ec_h2 C H) (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_490 ec9403_3318_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_1061 I A ec_h2 C H) (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_330 ec9403_3318_1_258 (ec9403_3318_1_1063 I A ec_h2 C H ec9403_3318_1_23 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_333 (ec9403_3318_1_1159 I A ec_h2 C H)) (ec9403_3318_1_1063 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec9403_3318_1_1189 I A ec_h2 C H))) (ec9403_3318_1_1058 I A ec_h2 C H ec9403_3318_1_87 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_911 I A ec_h2 C H) (ec9403_3318_1_1065 I A ec_h2 C H)) (ec9403_3318_1_884 I A ec_h2 C H)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1392 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_927) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_927 Bool.false (nat_lit 255) (ec9403_3318_1_1388 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1393 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) (Nat.add ec9403_3318_1_362 ec9403_3318_1_444) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_943 I A C H ec9403_3318_1_186 (ec9403_3318_1_563 I A C) ec9403_3318_1_362 ec9403_3318_1_444 (ec9403_3318_1_950 I A C H ec9403_3318_1_125 ec9403_3318_1_288 (nat_lit 1275) (ec9403_3318_1_933 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5484)) (ec9403_3318_1_1162 I A C H))) (ec9403_3318_1_954 I A C H (ec9403_3318_1_542 I A C) ec9403_3318_1_420 (nat_lit 32) (ec9403_3318_1_929 I A C H ec9403_3318_1_106 (ec9403_3318_1_542 I A C) (ec9403_3318_1_738 I A C H) (ec9403_3318_1_1098 I A C H))) (ec9403_3318_1_1381 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1394 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) (Nat.add ec9403_3318_1_369 ec9403_3318_1_436) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_945 I A C H ec9403_3318_1_196 (ec9403_3318_1_571 I A C) ec9403_3318_1_369 ec9403_3318_1_436 (ec9403_3318_1_949 I A C H ec9403_3318_1_125 ec9403_3318_1_318 (nat_lit 2125) (ec9403_3318_1_930 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9268)) (ec9403_3318_1_1161 I A C H))) (ec9403_3318_1_953 I A C H (ec9403_3318_1_541 I A C) ec9403_3318_1_413 (nat_lit 64) (ec9403_3318_1_937 I A C H ec9403_3318_1_91 (ec9403_3318_1_541 I A C) (ec9403_3318_1_739 I A C H) (ec9403_3318_1_1099 I A C H))) (ec9403_3318_1_1382 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1395 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_184 A ec_h2) ec9403_3318_1_510) (Nat.add ec9403_3318_1_754 ec9403_3318_1_678) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1170 I A ec_h2 C n H (ec9403_3318_1_184 A ec_h2) ec9403_3318_1_510 ec9403_3318_1_754 ec9403_3318_1_678 (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_484 (ec9403_3318_1_184 A ec_h2) (ec9403_3318_1_1086 I A C n H) (ec9403_3318_1_1221 I A ec_h2 C n H)) (ec9403_3318_1_1285 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1396 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) ec9403_3318_1_838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) (Nat.add ec9403_3318_1_593 ec9403_3318_1_838) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_952 I A C H ec9403_3318_1_593 ec9403_3318_1_838 Bool.false Bool.false (ec9403_3318_1_1393 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1397 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) ec9403_3318_1_837 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) (Nat.add ec9403_3318_1_595 ec9403_3318_1_837) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_951 I A C H ec9403_3318_1_595 ec9403_3318_1_837 Bool.false Bool.false (ec9403_3318_1_1394 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1398 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real (ec9403_3318_1_626 I A C H) (ec9403_3318_1_585 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_847 ec9403_3318_1_643) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1321 I A C n H (ec9403_3318_1_1114 I A C n H ec9403_3318_1_150 (ec9403_3318_1_626 I A C H) ec9403_3318_1_727 (ec9403_3318_1_1226 I A C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1399 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_895 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_257 (ec9403_3318_1_1049 I A ec_h2 C H) (ec9403_3318_1_408 ec9403_3318_1_719) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_895 I A ec_h2 C H) (nat_lit 0) ec9403_3318_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_3318_1_1061 I A ec_h2 C H)) (ec9403_3318_1_1063 I A ec_h2 C H ec9403_3318_1_87 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_911 I A ec_h2 C H) (ec9403_3318_1_1065 I A ec_h2 C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_1391 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1400 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_3318_1_895 I A ec_h2 C H))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec9403_3318_1_121 A ec_h2))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec9403_3318_1_895 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) (ec9403_3318_1_121 A ec_h2)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_88 (nat_lit 2) (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1399 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1401 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE (ec9403_3318_1_626 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_624 I A C H) ec9403_3318_1_501) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_629 ec9403_3318_1_856) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1120 I A C n H (ec9403_3318_1_626 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_624 I A C H) ec9403_3318_1_501) ec9403_3318_1_629 ec9403_3318_1_856 (ec9403_3318_1_1115 I A C n H ec9403_3318_1_150 (ec9403_3318_1_626 I A C H) ec9403_3318_1_727 (ec9403_3318_1_1226 I A C n H)) (ec9403_3318_1_1314 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1403 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_908 I A ec_h2 C H) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_170 A ec_h2) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_170 A ec_h2)) (ec9403_3318_1_908 I A ec_h2 C H) (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_1400 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1405 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H))) (Nat.add ec9403_3318_1_698 ec9403_3318_1_708) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1264 I A ec_h2 C n H (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_377 (ec9403_3318_1_7 H) (ec9403_3318_1_1003 I A C H) (ec9403_3318_1_1236 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1409 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_847 ec9403_3318_1_643) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1398 I A C n H (ec9403_3318_1_1201 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1410 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (ec9403_3318_1_626 I A C H) ec9403_3318_1_677 → @Eq.{1} Real (ec9403_3318_1_626 I A C H) (ec9403_3318_1_585 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_877 ec9403_3318_1_677) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H (ec9403_3318_1_585 I A C H) (ec9403_3318_1_626 I A C H) ec9403_3318_1_877 ec9403_3318_1_677 (ec9403_3318_1_1405 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1412 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_3318_1_908 I A ec_h2 C H)) (ec9403_3318_1_606 ec9403_3318_1_524) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 148528) ec9403_3318_1_601 (Nat.add (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) (Nat.mul (Nat.succ n_1) (Nat.add (ec9403_3318_1_606 ec9403_3318_1_524) (Nat.add ec9403_3318_1_754 ec9403_3318_1_678))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) Bool.true → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_908 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_908 I A ec_h2 C H) (Nat.add ec9403_3318_1_754 ec9403_3318_1_678) (ec9403_3318_1_606 ec9403_3318_1_524) (ec9403_3318_1_1395 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1413 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.mul (Nat.succ (nat_lit 127)) ec9403_3318_1_967) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1119 I A C n H ec9403_3318_1_967 Bool.false (nat_lit 127) (ec9403_3318_1_1409 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1414 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE ec9403_3318_1_200 (ec9403_3318_1_7 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_656 ec9403_3318_1_710) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1319 I A ec_h2 C n H (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_377 (ec9403_3318_1_7 H) (ec9403_3318_1_1003 I A C H) (ec9403_3318_1_1236 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1415 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_656 ec9403_3318_1_710) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1414 I A ec_h2 C n H (ec9403_3318_1_477 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1416 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_863) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_863 Bool.false (nat_lit 255) (ec9403_3318_1_1415 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1417 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) (Nat.add ec9403_3318_1_595 ec9403_3318_1_837) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1397 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_951 I A C H ec9403_3318_1_497 ec9403_3318_1_740 Bool.false Bool.false (ec9403_3318_1_946 I A C H ec9403_3318_1_478 Bool.false (nat_lit 63) (ec9403_3318_1_945 I A C H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_7 H) (nat_lit 0) ec9403_3318_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_940 I A C H)) (ec9403_3318_1_937 I A C H ec9403_3318_1_153 (ec9403_3318_1_7 H) (ec9403_3318_1_862 I A C H) (ec9403_3318_1_931 I A C H)) (ec9403_3318_1_701 I A ec_h0 ec_h2 C n H h))) (ec9403_3318_1_946 I A C H ec9403_3318_1_717 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_940 I A C H) (ec9403_3318_1_589 I A C H) (ec9403_3318_1_624 I A C H) ec9403_3318_1_611 ec9403_3318_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_940 I A C H) (ec9403_3318_1_541 I A C) (ec9403_3318_1_7 H) ec9403_3318_1_424 ec9403_3318_1_449 (ec9403_3318_1_930 I A C H ec9403_3318_1_91 (ec9403_3318_1_541 I A C) (ec9403_3318_1_739 I A C H) (ec9403_3318_1_1099 I A C H)) (ec9403_3318_1_930 I A C H ec9403_3318_1_153 (ec9403_3318_1_7 H) (ec9403_3318_1_862 I A C H) (ec9403_3318_1_931 I A C H))) (ec9403_3318_1_937 I A C H ec9403_3318_1_47 (ec9403_3318_1_624 I A C H) ec9403_3318_1_319 (ec9403_3318_1_1136 I A C H)) (ec9403_3318_1_1200 I A ec_h0 ec_h2 C n H h))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1418 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) (Nat.add ec9403_3318_1_593 ec9403_3318_1_838) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1396 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_952 I A C H ec9403_3318_1_498 ec9403_3318_1_741 Bool.false Bool.false (ec9403_3318_1_948 I A C H ec9403_3318_1_467 Bool.false (nat_lit 31) (ec9403_3318_1_943 I A C H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_7 H) (nat_lit 0) ec9403_3318_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_938 I A C H)) (ec9403_3318_1_929 I A C H ec9403_3318_1_163 (ec9403_3318_1_7 H) (ec9403_3318_1_865 I A C H) (ec9403_3318_1_928 I A C H)) (ec9403_3318_1_701 I A ec_h0 ec_h2 C n H h))) (ec9403_3318_1_948 I A C H ec9403_3318_1_718 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_938 I A C H) (ec9403_3318_1_585 I A C H) (ec9403_3318_1_626 I A C H) ec9403_3318_1_622 ec9403_3318_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_938 I A C H) (ec9403_3318_1_542 I A C) (ec9403_3318_1_7 H) ec9403_3318_1_412 ec9403_3318_1_439 (ec9403_3318_1_933 I A C H ec9403_3318_1_106 (ec9403_3318_1_542 I A C) (ec9403_3318_1_738 I A C H) (ec9403_3318_1_1098 I A C H)) (ec9403_3318_1_933 I A C H ec9403_3318_1_163 (ec9403_3318_1_7 H) (ec9403_3318_1_865 I A C H) (ec9403_3318_1_928 I A C H))) (ec9403_3318_1_929 I A C H ec9403_3318_1_33 (ec9403_3318_1_626 I A C H) ec9403_3318_1_304 (ec9403_3318_1_1135 I A C H)) (ec9403_3318_1_1201 I A ec_h0 ec_h2 C n H h))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1419 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE (ec9403_3318_1_964 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_908 I A ec_h2 C H) ec9403_3318_1_512) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_764 ec9403_3318_1_906) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1173 I A ec_h2 C n H (ec9403_3318_1_964 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_908 I A ec_h2 C H) ec9403_3318_1_512) ec9403_3318_1_764 ec9403_3318_1_906 (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_511 (ec9403_3318_1_964 I A ec_h2 C H) (ec9403_3318_1_1096 I A ec_h2 C n H) (ec9403_3318_1_1215 I A ec_h2 C n H)) (ec9403_3318_1_1378 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1420 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_919 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_872 ec9403_3318_1_919) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_872 ec9403_3318_1_919 Bool.false Bool.false (ec9403_3318_1_1416 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1422 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_646 ec9403_3318_1_828) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_646 ec9403_3318_1_828 Bool.true Bool.false (ec9403_3318_1_1119 I A C n H ec9403_3318_1_621 Bool.true (nat_lit 465) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_1116 I A C n H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_598 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_1116 I A C n H)) (ec9403_3318_1_1114 I A C n H ec9403_3318_1_21 ec9403_3318_1_125 ec9403_3318_1_226 (ec9403_3318_1_1231 I A C n H)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec9403_3318_1_1358 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1423 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_186 (ec9403_3318_1_645 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) (Nat.add ec9403_3318_1_593 ec9403_3318_1_838) ec9403_3318_1_186 (ec9403_3318_1_645 I A C H) (Nat.mul (nat_lit 1275) ec9403_3318_1_317) (Nat.mul (nat_lit 32) ec9403_3318_1_400) (ec9403_3318_1_954 I A C H ec9403_3318_1_125 ec9403_3318_1_317 (nat_lit 1275) (ec9403_3318_1_929 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5484)) (ec9403_3318_1_1162 I A C H))) (ec9403_3318_1_950 I A C H (ec9403_3318_1_626 I A C H) ec9403_3318_1_400 (nat_lit 32) (ec9403_3318_1_933 I A C H ec9403_3318_1_33 (ec9403_3318_1_626 I A C H) ec9403_3318_1_304 (ec9403_3318_1_1135 I A C H))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1418 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1424 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_196 (ec9403_3318_1_647 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) (Nat.add ec9403_3318_1_595 ec9403_3318_1_837) ec9403_3318_1_196 (ec9403_3318_1_647 I A C H) (Nat.mul (nat_lit 2125) ec9403_3318_1_298) (Nat.mul (nat_lit 64) ec9403_3318_1_364) (ec9403_3318_1_953 I A C H ec9403_3318_1_125 ec9403_3318_1_298 (nat_lit 2125) (ec9403_3318_1_937 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9268)) (ec9403_3318_1_1161 I A C H))) (ec9403_3318_1_949 I A C H (ec9403_3318_1_624 I A C H) ec9403_3318_1_364 (nat_lit 64) (ec9403_3318_1_930 I A C H ec9403_3318_1_47 (ec9403_3318_1_624 I A C H) ec9403_3318_1_319 (ec9403_3318_1_1136 I A C H))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1417 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1428 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 148528) ec9403_3318_1_601 (Nat.add (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) (Nat.mul (Nat.succ n_1) (Nat.add (ec9403_3318_1_606 ec9403_3318_1_524) (Nat.add ec9403_3318_1_754 ec9403_3318_1_678))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) Bool.true → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_908 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1412 I A ec_h2 C n H (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_524 (ec9403_3318_1_908 I A ec_h2 C H) (ec9403_3318_1_1128 I A ec_h2 C n H) (ec9403_3318_1_1209 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1429 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 148528) ec9403_3318_1_601 (Nat.add (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add (ec9403_3318_1_606 ec9403_3318_1_524) (Nat.add ec9403_3318_1_754 ec9403_3318_1_678))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) Bool.true → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_908 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1428 I A ec_h2 C n H (nat_lit 255)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1430 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) Bool.true → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_603 A ec_h2) (ec9403_3318_1_908 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1429 I A ec_h2 C n H (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1432 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) (Nat.add ec9403_3318_1_314 ec9403_3318_1_430) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_900 I A C H) ec9403_3318_1_196 (ec9403_3318_1_647 I A C H) ec9403_3318_1_314 ec9403_3318_1_430 (ec9403_3318_1_904 I A C H ec9403_3318_1_125 ec9403_3318_1_215 (nat_lit 2125) (ec9403_3318_1_901 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472)) (ec9403_3318_1_1129 I A C H))) (ec9403_3318_1_905 I A C H (ec9403_3318_1_624 I A C H) ec9403_3318_1_376 (nat_lit 64) (ec9403_3318_1_902 I A C H ec9403_3318_1_108 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_726 I A C H) (ec9403_3318_1_903 I A C H))) (ec9403_3318_1_1424 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1433 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) (Nat.mul (Nat.succ (nat_lit 65535)) ec9403_3318_1_553) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_907 I A C H ec9403_3318_1_553 Bool.false (nat_lit 65535) (ec9403_3318_1_1432 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1434 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.add ec9403_3318_1_393 ec9403_3318_1_462) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_944 I A C H ec9403_3318_1_186 (ec9403_3318_1_645 I A C H) ec9403_3318_1_393 ec9403_3318_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_936 I A C H) ec9403_3318_1_125 ec9403_3318_1_342 (nat_lit 1275) (ec9403_3318_1_939 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10348)) (ec9403_3318_1_1154 I A C H))) (ec9403_3318_1_947 I A C H (ec9403_3318_1_626 I A C H) ec9403_3318_1_448 (nat_lit 32) (ec9403_3318_1_935 I A C H ec9403_3318_1_141 (ec9403_3318_1_626 I A C H) ec9403_3318_1_751 (ec9403_3318_1_934 I A C H))) (ec9403_3318_1_1423 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1435 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) ec9403_3318_1_694 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) (Nat.add ec9403_3318_1_590 ec9403_3318_1_694) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_900 I A C H) ec9403_3318_1_590 ec9403_3318_1_694 Bool.false Bool.true (ec9403_3318_1_1433 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1436 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) ec9403_3318_1_433 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.add ec9403_3318_1_619 ec9403_3318_1_433) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_955 I A C H ec9403_3318_1_619 ec9403_3318_1_433 Bool.false Bool.true (ec9403_3318_1_1434 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1440 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.add ec9403_3318_1_619 ec9403_3318_1_433) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1436 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_956 I A C H ec9403_3318_1_383 Bool.true (nat_lit 26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_936 I A C H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_936 I A C H)) (ec9403_3318_1_1179 I A C H) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1442 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) (Nat.add ec9403_3318_1_590 ec9403_3318_1_694) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1435 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_907 I A C H ec9403_3318_1_670 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_900 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec9403_3318_1_624 I A C H)) (ec9403_3318_1_620 I A C H ec9403_3318_1_180) ec9403_3318_1_418 ec9403_3318_1_506 (ec9403_3318_1_904 I A C H (ec9403_3318_1_624 I A C H) ec9403_3318_1_384 (nat_lit 65536) (ec9403_3318_1_901 I A C H ec9403_3318_1_108 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_726 I A C H) (ec9403_3318_1_903 I A C H))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_3318_1_900 I A C H) (ec9403_3318_1_605 I A C H) ec9403_3318_1_180 ec9403_3318_1_307 ec9403_3318_1_289 (ec9403_3318_1_902 I A C H ec9403_3318_1_46 (ec9403_3318_1_605 I A C H) ec9403_3318_1_341 (ec9403_3318_1_1095 I A C H)) (ec9403_3318_1_968 I A C H (nat_lit 1048576) (ec9403_3318_1_1139 I A C H))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec9403_3318_1_605 I A C H)).2.1 (ec9403_3318_1_818 I A ec_h0 ec_h2 C n H h))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1444 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_875 ec9403_3318_1_851) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1326 I A ec_h2 C H (ec9403_3318_1_1362 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1447 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.add ec9403_3318_1_735 ec9403_3318_1_743) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_955 I A C H ec9403_3318_1_735 ec9403_3318_1_743 Bool.false Bool.true (ec9403_3318_1_955 I A C H ec9403_3318_1_455 ec9403_3318_1_588 Bool.false Bool.false (ec9403_3318_1_956 I A C H ec9403_3318_1_410 Bool.false (nat_lit 31) (ec9403_3318_1_944 I A C H ec9403_3318_1_200 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_401 (nat_lit 0) (ec9403_3318_1_939 I A C H ec9403_3318_1_60 ec9403_3318_1_200 ec9403_3318_1_325 (ec9403_3318_1_1132 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec9403_3318_1_936 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec9403_3318_1_200 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec9403_3318_1_956 I A C H ec9403_3318_1_555 Bool.false (nat_lit 1247) (ec9403_3318_1_944 I A C H ec9403_3318_1_493 ec9403_3318_1_125 ec9403_3318_1_416 ec9403_3318_1_296 (ec9403_3318_1_939 I A C H ec9403_3318_1_104 ec9403_3318_1_493 ec9403_3318_1_522 (ec9403_3318_1_1097 I A C H)) (ec9403_3318_1_1179 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec9403_3318_1_493 ec9403_3318_1_125 ec9403_3318_1_607)))) (ec9403_3318_1_1440 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1448 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_867 ec9403_3318_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1332 I A C n H (ec9403_3318_1_1385 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1452 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1000 ec9403_3318_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1335 I A C n H (ec9403_3318_1_1389 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1453 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_889 ec9403_3318_1_970) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1256 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1413 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1454 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real (ec9403_3318_1_626 I A C H) (ec9403_3318_1_585 I A C H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_877 ec9403_3318_1_677) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1410 I A ec_h2 C n H (ec9403_3318_1_1261 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1455 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec9403_3318_1_608 (ec9403_3318_1_626 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) (Nat.add ec9403_3318_1_735 ec9403_3318_1_743) ec9403_3318_1_608 (ec9403_3318_1_626 I A C H) (Nat.add ec9403_3318_1_380 ec9403_3318_1_441) (ec9403_3318_1_279 ec9403_3318_1_141) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_3318_1_936 I A C H) ec9403_3318_1_200 ec9403_3318_1_516 ec9403_3318_1_380 ec9403_3318_1_441 (ec9403_3318_1_935 I A C H ec9403_3318_1_60 ec9403_3318_1_200 ec9403_3318_1_325 (ec9403_3318_1_1132 I A C H)) (ec9403_3318_1_947 I A C H ec9403_3318_1_493 ec9403_3318_1_425 (nat_lit 39) (ec9403_3318_1_935 I A C H ec9403_3318_1_104 ec9403_3318_1_493 ec9403_3318_1_522 (ec9403_3318_1_1097 I A C H)))) (ec9403_3318_1_939 I A C H ec9403_3318_1_141 (ec9403_3318_1_626 I A C H) ec9403_3318_1_751 (ec9403_3318_1_934 I A C H)) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_1447 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1456 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_1083 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1056 ec9403_3318_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_1056 ec9403_3318_1_1083 Bool.false Bool.false (ec9403_3318_1_1453 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1457 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_922 ec9403_3318_1_923) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1357 I A ec_h2 C n H (ec9403_3318_1_1380 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1458 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_1133 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1103 ec9403_3318_1_1133) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_1103 ec9403_3318_1_1133 Bool.false Bool.false (ec9403_3318_1_1452 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1459 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_877 ec9403_3318_1_677) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1454 I A ec_h2 C n H (ec9403_3318_1_1201 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1461 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_3318_1_602 I A C H) ec9403_3318_1_178 → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec9403_3318_1_602 I A C H) ec9403_3318_1_178) (ec9403_3318_1_626 I A C H) ec9403_3318_1_608 (ec9403_3318_1_88 (nat_lit 39) (ec9403_3318_1_602 I A C H) ec9403_3318_1_125 (ec9403_3318_1_1199 I A ec_h0 ec_h2 C n H h)) (ec9403_3318_1_1455 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1462 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec9403_3318_1_178 (ec9403_3318_1_602 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec9403_3318_1_602 I A C H) ec9403_3318_1_178 (ec9403_3318_1_1461 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1463 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_990) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_990 Bool.false (nat_lit 255) (ec9403_3318_1_1459 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1464 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_1037 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1055 ec9403_3318_1_1037) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_1055 ec9403_3318_1_1037 Bool.false Bool.false (ec9403_3318_1_1457 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1466 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_845 ec9403_3318_1_854) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1387 I A ec_h2 C H (ec9403_3318_1_1372 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1467 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) ec9403_3318_1_973 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_1007 ec9403_3318_1_973) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1147 I A ec_h2 C H ec9403_3318_1_1007 ec9403_3318_1_973 Bool.false Bool.true (ec9403_3318_1_1466 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1468 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_872 ec9403_3318_1_919) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1420 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1390 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1469 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_821 ec9403_3318_1_926) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1376 I A C n H (ec9403_3318_1_1422 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1470 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_1091 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1024 ec9403_3318_1_1091) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_1024 ec9403_3318_1_1091 Bool.true Bool.false (ec9403_3318_1_1469 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1471 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_485 ec9403_3318_1_581) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1259 I A ec_h2 C H (ec9403_3318_1_1462 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1472 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ (nat_lit 1)) ec9403_3318_1_749) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1150 I A ec_h2 C H ec9403_3318_1_749 Bool.true (nat_lit 1) (ec9403_3318_1_1471 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1473 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) ec9403_3318_1_808 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add ec9403_3318_1_758 ec9403_3318_1_808) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1147 I A ec_h2 C H ec9403_3318_1_758 ec9403_3318_1_808 Bool.true Bool.true (ec9403_3318_1_1472 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1483 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1024 ec9403_3318_1_1091) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1470 I A C n H (ec9403_3318_1_1448 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1485 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) ec9403_3318_1_1184 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add ec9403_3318_1_1131 ec9403_3318_1_1184) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1121 I A C n H ec9403_3318_1_1131 ec9403_3318_1_1184 Bool.true Bool.false (ec9403_3318_1_1483 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1486 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1055 ec9403_3318_1_1037) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1464 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1468 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1487 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_1137 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1112 ec9403_3318_1_1137) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_1112 ec9403_3318_1_1137 Bool.false Bool.true (ec9403_3318_1_1486 I A ec_h0 ec_h2 C n H h)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_432 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_437 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_464 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_469 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_474 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_476 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_498 :
    Nat :=
  ec1702_3440_1_464 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_499 :
    Nat :=
  ec1702_3440_1_474 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_507 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_345), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 s ec1702_3440_1_345 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_509 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_312) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_518 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_345) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_345 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_521 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_345) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_523 :
    Nat :=
  ec1702_3440_1_469 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_538 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_312) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec1702_3440_1_312 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_540 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_379) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_543 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_345) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_345 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_545 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_312) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_547 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_379) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_379 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_561 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_379) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec1702_3440_1_379 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_569 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_312), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 s ec1702_3440_1_312 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_576 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_371), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 s ec1702_3440_1_371 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52) ec1702_3440_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_585 :
    Nat :=
  ec1702_3440_1_432 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_588 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec1702_3440_1_312) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_312 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec1702_3440_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_591 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_385), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 s ec1702_3440_1_385 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec1702_3440_1_385

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_601 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec1702_3440_1_345) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5776) ec1702_3440_1_345 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec1702_3440_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_605 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec1702_3440_1_385) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec1702_3440_1_385

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_609 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_371) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52) ec1702_3440_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_618 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_371) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec1702_3440_1_371 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_371 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52) ec1702_3440_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) ec1702_3440_1_321

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_621 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) ec1702_3440_1_371) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec1702_3440_1_371 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_371 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52) ec1702_3440_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_623 :
    Nat :=
  ec1702_3440_1_476 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_379) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_379 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_626 :
    Nat :=
  ec1702_3440_1_437 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_628 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec1702_3440_1_379), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 s ec1702_3440_1_379 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec1702_3440_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_637 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_619

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_641 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_647 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_654 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_619

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_656 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_657 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_585

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_662 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_498

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_665 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_499

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_669 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_687 :
    Nat :=
  ec1702_3440_1_656 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_692 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_699 :
    Nat :=
  ec1702_3440_1_469 ec1702_3440_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_704 :
    Nat :=
  Nat.mul (nat_lit 425) ec1702_3440_1_623

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_706 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_537) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_537 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9889848) ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_711 :
    Nat :=
  ec1702_3440_1_647 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_718 :
    Nat :=
  ec1702_3440_1_669 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_722 :
    Nat :=
  ec1702_3440_1_641 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_731 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_537) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9889848) ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_769 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_589) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3236) ec1702_3440_1_589 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_771 :
    Nat :=
  ec1702_3440_1_464 ec1702_3440_1_74

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_773 :
    Nat :=
  Nat.mul (nat_lit 425) ec1702_3440_1_523

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_775 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_537) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9889848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9889848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_537 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9889848) ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_777 :
    Nat :=
  ec1702_3440_1_437 ec1702_3440_1_74

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_779 :
    Nat :=
  ec1702_3440_1_654 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_782 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_589) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_785 :
    Nat :=
  Nat.mul (nat_lit 297) ec1702_3440_1_626

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_786 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_537) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9889848) ec1702_3440_1_537 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9889848) ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9889848) ec1702_3440_1_537), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 s ec1702_3440_1_537 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9889848) ec1702_3440_1_537

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_790 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_589) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_589 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_808 :
    Nat :=
  ec1702_3440_1_637 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_819 :
    Nat :=
  ec1702_3440_1_476 ec1702_3440_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_824 :
    Nat :=
  ec1702_3440_1_474 ec1702_3440_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_827 :
    Nat :=
  ec1702_3440_1_432 ec1702_3440_1_101

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_835 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_589) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_589 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_858 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec1702_3440_1_589), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 s ec1702_3440_1_589 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec1702_3440_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_875 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_824

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_879 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_331 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_331 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_331 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ (ec1702_3440_1_643 I A C n).2.2.2.2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_886 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_896 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_827

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_905 :
    Nat :=
  Nat.mul (nat_lit 425) ec1702_3440_1_711

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_907 :
    Nat :=
  Nat.mul (nat_lit 2472459) ec1702_3440_1_687

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_913 :
    Nat :=
  Nat.mul (nat_lit 11) ec1702_3440_1_722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_929 :
    Nat :=
  Nat.mul (nat_lit 425) ec1702_3440_1_819

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_931 :
    Nat :=
  Nat.mul (nat_lit 297) ec1702_3440_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_940 :
    Nat :=
  ec1702_3440_1_669 ec1702_3440_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_942 :
    Nat :=
  ec1702_3440_1_476 ec1702_3440_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_946 :
    Nat :=
  Nat.mul (nat_lit 2472459) ec1702_3440_1_722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_951 :
    Nat :=
  ec1702_3440_1_637 ec1702_3440_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_971 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_771

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_978 :
    Nat :=
  ec1702_3440_1_437 ec1702_3440_1_229

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_980 :
    Nat :=
  ec1702_3440_1_474 ec1702_3440_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_983 :
    Nat :=
  ec1702_3440_1_469 ec1702_3440_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_985 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_699

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_987 :
    Nat :=
  ec1702_3440_1_647 ec1702_3440_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_990 :
    Nat :=
  ec1702_3440_1_656 ec1702_3440_1_75

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_992 :
    Nat :=
  ec1702_3440_1_641 ec1702_3440_1_75

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_995 :
    Nat :=
  Nat.mul (nat_lit 2472448) ec1702_3440_1_722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_998 :
    Nat :=
  Nat.mul (nat_lit 425) ec1702_3440_1_699

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_999 :
    Nat :=
  Nat.mul (nat_lit 2093) ec1702_3440_1_779

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1004 :
    Nat :=
  ec1702_3440_1_432 ec1702_3440_1_201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1005 :
    Nat :=
  ec1702_3440_1_464 ec1702_3440_1_229

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1007 :
    Nat :=
  Nat.mul (nat_lit 2) ec1702_3440_1_824

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1009 :
    Nat :=
  ec1702_3440_1_654 ec1702_3440_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1018 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_777

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1029 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u → ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short H (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.y I A u (ec1702_3440_1_177 I A C) i) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (t : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.sy I A ec_h0 ec_h1 ec_h2 C H u t (ec1702_3440_1_177 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1030 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_980

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1033 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_331 I A C) ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_331 I A C) ec1702_3440_1_306) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec1702_3440_1_331 I A C) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1036 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_931

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1049 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_940

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1053 :
    Nat :=
  ec1702_3440_1_656 ec1702_3440_1_235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1054 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1005

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1056 :
    Nat :=
  ec1702_3440_1_654 ec1702_3440_1_278

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1068 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_983

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1092 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_978

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1098 :
    Nat :=
  ec1702_3440_1_637 ec1702_3440_1_278

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1102 :
    Nat :=
  ec1702_3440_1_669 ec1702_3440_1_245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1112 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_942

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1114 :
    Nat :=
  ec1702_3440_1_641 ec1702_3440_1_235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1122 :
    Nat :=
  ec1702_3440_1_647 ec1702_3440_1_245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1140 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_951

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1142 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_198) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec1702_3440_1_331 I A C) ec1702_3440_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 10))).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1143 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_331 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ (ec1702_3440_1_879 I A C n).2.2.2.2.2.2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1166 :
    Nat :=
  Nat.mul (nat_lit 32) ec1702_3440_1_1098

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1177 :
    Nat :=
  ec1702_3440_1_656 ec1702_3440_1_353

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1180 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1053

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1192 :
    Nat :=
  ec1702_3440_1_647 ec1702_3440_1_332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1194 :
    Nat :=
  ec1702_3440_1_641 ec1702_3440_1_353

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1197 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_1102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1204 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_1122

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1212 :
    Nat :=
  ec1702_3440_1_669 ec1702_3440_1_332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1221 :
    Nat :=
  ec1702_3440_1_637 ec1702_3440_1_321

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1222 :
    Nat :=
  ec1702_3440_1_654 ec1702_3440_1_321

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1223 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_331 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec1702_3440_1_602 I A C ec1702_3440_1_212 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1224 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_198)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_331 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_198) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec1702_3440_1_602 I A C ec1702_3440_1_198 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1240 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec1702_3440_1_1223 I A C).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1244 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec1702_3440_1_1224 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1245 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec1702_3440_1_331 I A C) ec1702_3440_1_212)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_212 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_331 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec1702_3440_1_1223 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1272 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_1192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1282 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_1212

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1304 :
    Nat :=
  ec1702_3440_1_665 ec1702_3440_1_827

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1310 :
    Nat :=
  ec1702_3440_1_657 ec1702_3440_1_827

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1324 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_1288 I A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1288 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_1288 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1327 :
    Nat :=
  ec1702_3440_1_896 ec1702_3440_1_585

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1328 :
    Nat :=
  ec1702_3440_1_662 ec1702_3440_1_777

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1331 :
    Nat :=
  ec1702_3440_1_875 ec1702_3440_1_585

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1359 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_295 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec1702_3440_1_295 I ec_h0) n (ec1702_3440_1_574 I A ec_h0 ec_h2 C n H h) (ec1702_3440_1_188 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1363 :
    Nat :=
  ec1702_3440_1_657 ec1702_3440_1_1004

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1384 :
    Nat :=
  ec1702_3440_1_665 ec1702_3440_1_1004

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1396 :
    Nat :=
  ec1702_3440_1_662 ec1702_3440_1_978

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1403 :
    Nat :=
  Nat.add ec1702_3440_1_942 ec1702_3440_1_523

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1417 :
    Nat :=
  ec1702_3440_1_116 ec1702_3440_1_1328

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1423 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_266 d) :=
  fun (n : Real) ↦ ec1702_3440_1_347 (ec1702_3440_1_1187 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1428 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_266 d) :=
  fun (n : Real) ↦ ec1702_3440_1_374 (ec1702_3440_1_1187 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1432 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n) ec1702_3440_1_266 (ec1702_3440_1_1187 n) :=
  fun (n : Real) ↦ ec1702_3440_1_366 (ec1702_3440_1_1187 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1436 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_1429 I A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1443 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y a b c : Real), @Eq.{1} Real (ec1702_3440_1_1412 I A C) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1448 :
    Nat :=
  Nat.add ec1702_3440_1_1009 ec1702_3440_1_808

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1454 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1420 I A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec1702_3440_1_1420 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1455 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1457 :
    Nat :=
  ec1702_3440_1_896 ec1702_3440_1_1004

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1458 :
    Nat :=
  ec1702_3440_1_1030 ec1702_3440_1_827

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1461 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y a b c : Real), @Eq.{1} Real (ec1702_3440_1_1429 I A C) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) y) c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1466 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) c) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1468 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_1412 I A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1475 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) x y)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a b) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1476 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) c) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec1702_3440_1_1429 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1482 :
    Nat :=
  Nat.add ec1702_3440_1_704 ec1702_3440_1_985

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1490 :
    Nat :=
  Nat.add ec1702_3440_1_819 ec1702_3440_1_983

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1492 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1420 I A C) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1420 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1497 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) y → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.true (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1498 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_1403

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1500 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1420 I A C) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1501 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1505 :
    Nat :=
  ec1702_3440_1_116 ec1702_3440_1_1396

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1520 :
    Nat :=
  ec1702_3440_1_886 ec1702_3440_1_1122

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1567 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (f : Nat → Prop), @Eq.{1} Nat (ec1702_3440_1_184 I A C) (ec1702_3440_1_1329 I A C) → @Eq.{1} Prop (f (ec1702_3440_1_184 I A C)) (f (ec1702_3440_1_1329 I A C)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec1702_3440_1_144 (ec1702_3440_1_184 I A C) (ec1702_3440_1_1329 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1575 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_1490

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1580 :
    Nat :=
  ec1702_3440_1_45 ec1702_3440_1_1448

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1589 :
    Nat :=
  ec1702_3440_1_886 ec1702_3440_1_1192

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1600 :
    Nat :=
  Nat.add ec1702_3440_1_913 ec1702_3440_1_1053

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1605 :
    Nat :=
  Nat.add ec1702_3440_1_929 ec1702_3440_1_1068

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1611 :
    Nat :=
  Nat.add ec1702_3440_1_971 ec1702_3440_1_1092

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1621 :
    Nat :=
  Nat.add ec1702_3440_1_1054 ec1702_3440_1_1018

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1632 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_1520

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1644 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_166 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_166 n) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_166 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_166 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_166 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_166 n) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_166 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_166 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_166 n) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_166 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1412 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1412 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_166 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_166 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1412 I A C)))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_166 n) (ec1702_3440_1_1412 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1652 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_1420 I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec1702_3440_1_1420 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec1702_3440_1_1420 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) y) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_296 (ec1702_3440_1_1420 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1673 :
    Nat :=
  Nat.add ec1702_3440_1_999 ec1702_3440_1_1166

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1682 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec1702_3440_1_306 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) ec1702_3440_1_306) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) c) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec1702_3440_1_1429 I A C) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1683 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec1702_3440_1_306 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) ec1702_3440_1_306) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) c) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec1702_3440_1_1412 I A C) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1684 :
    Nat :=
  ec1702_3440_1_1036 ec1702_3440_1_1204

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1694 :
    Nat :=
  Nat.add ec1702_3440_1_946 ec1702_3440_1_1177

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1704 :
    Nat :=
  Nat.add ec1702_3440_1_995 ec1702_3440_1_1177

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1717 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_1589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1721 :
    Nat :=
  Nat.add ec1702_3440_1_1221 ec1702_3440_1_1140

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1731 :
    Nat :=
  Nat.add ec1702_3440_1_1194 ec1702_3440_1_1114

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1751 :
    Nat :=
  ec1702_3440_1_1036 ec1702_3440_1_1272

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1756 :
    Nat :=
  Nat.add ec1702_3440_1_1114 ec1702_3440_1_1194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1782 :
    Nat :=
  ec1702_3440_1_1030 ec1702_3440_1_1327

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1783 :
    Nat :=
  ec1702_3440_1_1030 ec1702_3440_1_1310

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1793 :
    Nat :=
  Nat.add ec1702_3440_1_1282 ec1702_3440_1_1102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1801 :
    Nat :=
  ec1702_3440_1_665 ec1702_3440_1_1457

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1804 :
    Nat :=
  Nat.add ec1702_3440_1_1197 ec1702_3440_1_1212

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1827 :
    Nat :=
  ec1702_3440_1_875 ec1702_3440_1_1363

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1892 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 ec1702_3440_1_385 ec1702_3440_1_1622 :=
  ec1702_3440_1_591 ec1702_3440_1_1622

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1894 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1588 ec1702_3440_1_385 ec1702_3440_1_1588 :=
  ec1702_3440_1_591 ec1702_3440_1_1588

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2013 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779 ec1702_3440_1_266 ec1702_3440_1_1779 :=
  ec1702_3440_1_366 ec1702_3440_1_1779

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2164 :
    Nat :=
  Nat.add ec1702_3440_1_1731 ec1702_3440_1_990

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2206 :
    Nat :=
  Nat.add ec1702_3440_1_1756 ec1702_3440_1_990

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2244 :
    Nat :=
  Nat.add ec1702_3440_1_1793 ec1702_3440_1_987

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2248 :
    Nat :=
  Nat.add ec1702_3440_1_1804 ec1702_3440_1_987

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2266 :
    Nat :=
  Nat.add ec1702_3440_1_1056 ec1702_3440_1_1721

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2325 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_2248

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2330 :
    Nat :=
  ec1702_3440_1_45 ec1702_3440_1_2266

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2336 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_2244

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2374 :
    Nat :=
  Nat.add ec1702_3440_1_1482 ec1702_3440_1_1575

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2454 :
    Nat :=
  Nat.add ec1702_3440_1_1605 ec1702_3440_1_1498

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2492 :
    Nat :=
  Nat.add ec1702_3440_1_1782 ec1702_3440_1_1304

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2688 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 (ec1702_3440_1_1187 n) ec1702_3440_1_158 ec1702_3440_1_688 :=
  fun (n : Real) ↦ ec1702_3440_1_339 (ec1702_3440_1_1187 n) ec1702_3440_1_158 n ec1702_3440_1_688 (ec1702_3440_1_1432 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2930 :
    Nat :=
  Nat.add ec1702_3440_1_1600 ec1702_3440_1_2164

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2951 :
    Nat :=
  Nat.add ec1702_3440_1_1694 ec1702_3440_1_2206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3003 :
    Nat :=
  Nat.add ec1702_3440_1_1673 ec1702_3440_1_2330

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3009 :
    Nat :=
  Nat.add ec1702_3440_1_1684 ec1702_3440_1_2336

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3032 :
    Nat :=
  Nat.add ec1702_3440_1_1751 ec1702_3440_1_2325

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3345 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec1702_3440_1_266 ec1702_3440_1_1779 ec1702_3440_1_158 ec1702_3440_1_688 :=
  ec1702_3440_1_339 ec1702_3440_1_1779 ec1702_3440_1_158 ec1702_3440_1_1247 ec1702_3440_1_688 ec1702_3440_1_2013

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6692 :
    (I A : Type) → (x : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → MulZeroClass.{0} (ec1702_3440_1_178 I A x) :=
  fun (I A : Type) (x : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @instMulZeroClassOfSemiring.{0} (ec1702_3440_1_178 I A x) Real.semiring

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_250

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldHomomorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of number field

Along an internal homomorphism `f : M.Hom K L`, absolute values
restrict correctly on the map of places, and means are unchanged
by pullback. See also the raw `NFHom` laws.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

/-! ### Pullback -/

section
omit [M.Basic]

@[simp] lemma pull_sub (a b) : f.pull (a - b) = f.pull a - f.pull b := by
  ext; simp

end

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end


