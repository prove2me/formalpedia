-- Prove2me | Definitions.hex_40.hex_9d.Def_OAIQ844VE206
-- name    : OAIQ844VE206
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:18:25.281699+00:00
-- url     : https://prove2.me/theorems/409dc83f-d0b2-5066-b53d-a795c75d9ee1
-- title:
--   Definitions bundle OAIQ844VE206 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 569 declarations of OpenAI's Lean: 253 definitions and 316 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1008`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1040`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1045`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1082`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1091`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1211`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1229`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1248`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1257`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1267`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1275`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1356` and 213 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE187`, `OAIQ844VE188` and `OAIQ844VE189` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE219`, `OAIQ844VE220` and `OAIQ844VE221`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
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
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_5b.hex_31.Def_OAIQ844VE187
import Definitions.hex_bb.hex_f8.Def_OAIQ844VE188
import Definitions.hex_fd.hex_d7.Def_OAIQ844VE189

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec9403_3318_1_1246 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (ec9403_3318_1_542 I A C) ec9403_3318_1_697 → @Eq.{1} Real (ec9403_3318_1_542 I A C) (ec9403_3318_1_344 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_736 ec9403_3318_1_697) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H (ec9403_3318_1_344 I A C) (ec9403_3318_1_542 I A C) ec9403_3318_1_736 ec9403_3318_1_697 (ec9403_3318_1_1175 I A ec_h2 C n H (ec9403_3318_1_235 I A C) ec9403_3318_1_724 (nat_lit 12) (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_429 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1020 I A C H) (ec9403_3318_1_1235 I A ec_h2 C n H)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1274 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_488 ec9403_3318_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_802 ec9403_3318_1_732) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H ec9403_3318_1_73 ec9403_3318_1_488 ec9403_3318_1_802 ec9403_3318_1_732 (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_558 ec9403_3318_1_73 (ec9403_3318_1_1152 I A ec_h2 C n H) (ec9403_3318_1_1205 I A ec_h2 C n H)) (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_435 ec9403_3318_1_488 (ec9403_3318_1_1042 I A C H) (ec9403_3318_1_1229 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1275 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_802 ec9403_3318_1_732) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1274 I A ec_h2 C n H ec9403_3318_1_544

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1294 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 2815)) ec9403_3318_1_960) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_960 Bool.false (nat_lit 2815) (ec9403_3318_1_1275 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1320 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_115 ec9403_3318_1_636 → @LE.le.{0} Real Real.instLE ec9403_3318_1_509 ec9403_3318_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_681 ec9403_3318_1_636) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1173 I A ec_h2 C n H ec9403_3318_1_509 ec9403_3318_1_115 ec9403_3318_1_681 ec9403_3318_1_636 (ec9403_3318_1_1286 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1325 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_1014 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_963 ec9403_3318_1_1014) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_963 ec9403_3318_1_1014 Bool.false Bool.false (ec9403_3318_1_1294 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1330 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_200 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add (nat_lit 0) ec9403_3318_1_650) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_200 (nat_lit 0) ec9403_3318_1_650 (ec9403_3318_1_1168 I A ec_h2 C n H) (ec9403_3318_1_1282 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1331 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add (nat_lit 0) ec9403_3318_1_650) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1330 I A ec_h2 C n H (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1333 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_493 ec9403_3318_1_667 → @Eq.{1} Real ec9403_3318_1_493 ec9403_3318_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_628 ec9403_3318_1_667) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H ec9403_3318_1_125 ec9403_3318_1_493 ec9403_3318_1_628 ec9403_3318_1_667 (ec9403_3318_1_1316 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1339 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add (nat_lit 0) ec9403_3318_1_638) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1169 I A ec_h2 C n H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_638 (ec9403_3318_1_1168 I A ec_h2 C n H) (ec9403_3318_1_1318 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1340 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add (nat_lit 0) ec9403_3318_1_638) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1339 I A ec_h2 C n H OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1342 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_671) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_671 Bool.false (nat_lit 255) (ec9403_3318_1_1331 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1344 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 8581)) ec9403_3318_1_652) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_652 Bool.true (nat_lit 8581) (ec9403_3318_1_1340 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1352 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_685 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_674 ec9403_3318_1_685) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_674 ec9403_3318_1_685 Bool.true Bool.false (ec9403_3318_1_1344 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1374 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_3318_1_131 ec9403_3318_1_70)) (Nat.add ec9403_3318_1_809 ec9403_3318_1_618) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1176 I A ec_h2 C n H ec9403_3318_1_131 ec9403_3318_1_70 ec9403_3318_1_809 ec9403_3318_1_618 (ec9403_3318_1_1175 I A ec_h2 C n H ec9403_3318_1_68 ec9403_3318_1_805 (nat_lit 1) (ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_573 ec9403_3318_1_68 (ec9403_3318_1_1153 I A ec_h2 C n H) (ec9403_3318_1_1167 I A ec_h2 C n H))) (ec9403_3318_1_1329 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1384 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_73 ec9403_3318_1_800 → @Eq.{1} Real ec9403_3318_1_73 ec9403_3318_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_897 ec9403_3318_1_800) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1174 I A ec_h2 C n H ec9403_3318_1_339 ec9403_3318_1_73 ec9403_3318_1_897 ec9403_3318_1_800 (ec9403_3318_1_1374 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1402 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real (ec9403_3318_1_542 I A C) (ec9403_3318_1_344 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_736 ec9403_3318_1_697) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1246 I A ec_h2 C n H (ec9403_3318_1_1253 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1404 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_736 ec9403_3318_1_697) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1402 I A ec_h2 C n H (ec9403_3318_1_460 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1406 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_73 ec9403_3318_1_339 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_897 ec9403_3318_1_800) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1384 I A ec_h2 C n H (ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_558 ec9403_3318_1_73 (ec9403_3318_1_1152 I A ec_h2 C n H) (ec9403_3318_1_1205 I A ec_h2 C n H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1407 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_897 ec9403_3318_1_800) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1406 I A ec_h2 C n H ec9403_3318_1_355

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1408 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 255)) ec9403_3318_1_888) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_888 Bool.false (nat_lit 255) (ec9403_3318_1_1404 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1411 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 2815)) ec9403_3318_1_1009) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_1009 Bool.false (nat_lit 2815) (ec9403_3318_1_1407 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1425 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @Eq.{1} Real ec9403_3318_1_493 ec9403_3318_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_628 ec9403_3318_1_667) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1333 I A ec_h2 C n H (ec9403_3318_1_1270 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1426 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_628 ec9403_3318_1_667) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1425 I A ec_h2 C n H ec9403_3318_1_607

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1431 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 8581)) ec9403_3318_1_841) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_841 Bool.false (nat_lit 8581) (ec9403_3318_1_1426 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1437 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_893 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_850 ec9403_3318_1_893) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_850 ec9403_3318_1_893 Bool.false Bool.false (ec9403_3318_1_1431 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1438 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @LE.le.{0} Real Real.instLE ec9403_3318_1_509 ec9403_3318_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_681 ec9403_3318_1_636) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1320 I A ec_h2 C n H (ec9403_3318_1_1341 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1439 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_681 ec9403_3318_1_636) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1438 I A ec_h2 C n H ec9403_3318_1_360

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1441 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ (nat_lit 10)) ec9403_3318_1_846) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H ec9403_3318_1_846 Bool.false (nat_lit 10) (ec9403_3318_1_1439 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1443 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_864 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_858 ec9403_3318_1_864) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_858 ec9403_3318_1_864 Bool.false Bool.true (ec9403_3318_1_1441 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1445 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_674 ec9403_3318_1_685) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1352 I A ec_h2 C n H (ec9403_3318_1_1342 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1446 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec9403_3318_1_195 (ec9403_3318_1_605 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) (Nat.add ec9403_3318_1_590 ec9403_3318_1_694) ec9403_3318_1_195 (ec9403_3318_1_605 I A C H) (Nat.mul (nat_lit 1127424) ec9403_3318_1_262) (ec9403_3318_1_190 ec9403_3318_1_46) (ec9403_3318_1_968 I A C H (nat_lit 1127424) (ec9403_3318_1_1139 I A C H)) (ec9403_3318_1_901 I A C H ec9403_3318_1_46 (ec9403_3318_1_605 I A C H) ec9403_3318_1_341 (ec9403_3318_1_1095 I A C H)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_1442 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1449 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) (Nat.add ec9403_3318_1_315 ec9403_3318_1_374) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_996 I A C H) ec9403_3318_1_195 (ec9403_3318_1_605 I A C H) ec9403_3318_1_315 ec9403_3318_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_996 I A C H) ec9403_3318_1_125 ec9403_3318_1_205 (nat_lit 1127424) (ec9403_3318_1_997 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404)) (ec9403_3318_1_1156 I A C H))) (ec9403_3318_1_998 I A C H ec9403_3318_1_81 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_873 I A C H) (ec9403_3318_1_995 I A C H)) (ec9403_3318_1_1446 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1450 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) ec9403_3318_1_666 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) (Nat.add ec9403_3318_1_540 ec9403_3318_1_666) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1016 I A C H ec9403_3318_1_666 Bool.true Bool.false (ec9403_3318_1_1449 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1451 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) ec9403_3318_1_812 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) (Nat.add ec9403_3318_1_540 ec9403_3318_1_812) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1016 I A C H ec9403_3318_1_812 Bool.true Bool.true (ec9403_3318_1_1449 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1460 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) (Nat.add ec9403_3318_1_540 ec9403_3318_1_666) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1450 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_996 I A C H) (ec9403_3318_1_811 I A C H) (ec9403_3318_1_835 I A C H) ec9403_3318_1_549 ec9403_3318_1_328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_996 I A C H) (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H) ec9403_3318_1_387 ec9403_3318_1_387 (ec9403_3318_1_1110 I A C H) (ec9403_3318_1_1110 I A C H)) (ec9403_3318_1_998 I A C H ec9403_3318_1_8 (ec9403_3318_1_835 I A C H) ec9403_3318_1_347 (ec9403_3318_1_1111 I A C H)) (ec9403_3318_1_815 I A C H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1465 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_963 ec9403_3318_1_1014) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1325 I A ec_h2 C n H (ec9403_3318_1_1411 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1474 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_850 ec9403_3318_1_893) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1437 I A ec_h2 C n H (ec9403_3318_1_1408 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1475 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_1089 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1025 ec9403_3318_1_1089) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_1025 ec9403_3318_1_1089 Bool.false Bool.false (ec9403_3318_1_1474 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1476 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_858 ec9403_3318_1_864) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1443 I A ec_h2 C n H (ec9403_3318_1_1445 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1477 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_1130 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1017 ec9403_3318_1_1130) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_1017 ec9403_3318_1_1130 Bool.true Bool.false (ec9403_3318_1_1476 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1478 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) (Nat.add ec9403_3318_1_540 ec9403_3318_1_812) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1451 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1460 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1479 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec9403_3318_1_187 (ec9403_3318_1_835 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_207 (ec9403_3318_1_986 I A C H) (ec9403_3318_1_543 ec9403_3318_1_812) ec9403_3318_1_187 (ec9403_3318_1_835 I A C H) (Nat.mul (nat_lit 2254848) ec9403_3318_1_250) ec9403_3318_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_996 I A C H) ec9403_3318_1_125 ec9403_3318_1_250 (nat_lit 2254848) (ec9403_3318_1_998 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404)) (ec9403_3318_1_1156 I A C H))) (ec9403_3318_1_997 I A C H ec9403_3318_1_8 (ec9403_3318_1_835 I A C H) ec9403_3318_1_347 (ec9403_3318_1_1111 I A C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_1478 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1480 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) (Nat.add ec9403_3318_1_365 ec9403_3318_1_428) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_1048 I A ec_h2 C H) ec9403_3318_1_187 (ec9403_3318_1_835 I A C H) ec9403_3318_1_365 ec9403_3318_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_1048 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_345 (nat_lit 2254848) (ec9403_3318_1_1050 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404)) (ec9403_3318_1_1202 I A ec_h2 C H))) (ec9403_3318_1_1047 I A ec_h2 C H ec9403_3318_1_81 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_914 I A ec_h2 C H) (ec9403_3318_1_1155 I A ec_h2 C H)) (ec9403_3318_1_1479 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1481 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) ec9403_3318_1_715 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) (Nat.add ec9403_3318_1_579 ec9403_3318_1_715) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1054 I A ec_h2 C H ec9403_3318_1_579 ec9403_3318_1_715 Bool.true Bool.false (ec9403_3318_1_1480 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1482 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) (Nat.add ec9403_3318_1_579 ec9403_3318_1_715) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1481 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_1048 I A ec_h2 C H) (ec9403_3318_1_853 I A ec_h2 C H) (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_623 ec9403_3318_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_1048 I A ec_h2 C H) (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H) ec9403_3318_1_443 ec9403_3318_1_423 (ec9403_3318_1_1050 I A ec_h2 C H ec9403_3318_1_156 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1026 I A ec_h2 C H) (ec9403_3318_1_1053 I A ec_h2 C H)) (ec9403_3318_1_1050 I A ec_h2 C H ec9403_3318_1_81 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_914 I A ec_h2 C H) (ec9403_3318_1_1155 I A ec_h2 C H))) (ec9403_3318_1_1047 I A ec_h2 C H ec9403_3318_1_8 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347 (ec9403_3318_1_1190 I A ec_h2 C H)) (ec9403_3318_1_852 I A ec_h2 C H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1484 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) (Nat.add ec9403_3318_1_468 ec9403_3318_1_848) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1054 I A ec_h2 C H ec9403_3318_1_468 ec9403_3318_1_848 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_1048 I A ec_h2 C H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_121 A ec_h2) (nat_lit 0) ec9403_3318_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_1048 I A ec_h2 C H)) (ec9403_3318_1_1047 I A ec_h2 C H ec9403_3318_1_156 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1026 I A ec_h2 C H) (ec9403_3318_1_1053 I A ec_h2 C H)) (ec9403_3318_1_78 A ec_h2)) (ec9403_3318_1_1482 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1488 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec9403_3318_1_187 (ec9403_3318_1_866 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) (Nat.add ec9403_3318_1_468 ec9403_3318_1_848) ec9403_3318_1_187 (ec9403_3318_1_866 I A ec_h2 C H) (Nat.mul (nat_lit 2254848) ec9403_3318_1_332) (ec9403_3318_1_274 ec9403_3318_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_1048 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_332 (nat_lit 2254848) (ec9403_3318_1_1047 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404)) (ec9403_3318_1_1202 I A ec_h2 C H))) (ec9403_3318_1_1050 I A ec_h2 C H ec9403_3318_1_8 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347 (ec9403_3318_1_1190 I A ec_h2 C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_1484 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1489 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1060 I A ec_h2 C H) (Nat.add ec9403_3318_1_321 ec9403_3318_1_328) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_1060 I A ec_h2 C H) ec9403_3318_1_187 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_321 ec9403_3318_1_328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_1060 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_205 (nat_lit 2254848) (ec9403_3318_1_1195 I A ec_h2 C H)) (ec9403_3318_1_1066 I A ec_h2 C H ec9403_3318_1_8 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347 (ec9403_3318_1_1160 I A ec_h2 C H)) (ec9403_3318_1_1488 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1490 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1060 I A ec_h2 C H) ec9403_3318_1_631 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1060 I A ec_h2 C H) (Nat.add ec9403_3318_1_502 ec9403_3318_1_631) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1060 I A ec_h2 C H) ec9403_3318_1_502 ec9403_3318_1_631 Bool.true Bool.false (ec9403_3318_1_1489 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1491 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1025 ec9403_3318_1_1089) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1475 I A ec_h2 C n H (ec9403_3318_1_1465 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1492 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1060 I A ec_h2 C H) (Nat.add ec9403_3318_1_502 ec9403_3318_1_631) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1490 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_1060 I A ec_h2 C H) (ec9403_3318_1_883 I A ec_h2 C H) (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_491 ec9403_3318_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_1060 I A ec_h2 C H) (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_311 ec9403_3318_1_205 (ec9403_3318_1_1062 I A ec_h2 C H ec9403_3318_1_8 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347 (ec9403_3318_1_1160 I A ec_h2 C H)) (ec9403_3318_1_1195 I A ec_h2 C H)) (ec9403_3318_1_1066 I A ec_h2 C H ec9403_3318_1_81 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_914 I A ec_h2 C H) (ec9403_3318_1_1064 I A ec_h2 C H)) (ec9403_3318_1_884 I A ec_h2 C H))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1493 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec9403_3318_1_192 (ec9403_3318_1_895 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_207 (ec9403_3318_1_1052 I A ec_h2 C H) (Nat.add ec9403_3318_1_502 ec9403_3318_1_631) ec9403_3318_1_192 (ec9403_3318_1_895 I A ec_h2 C H) (Nat.mul (nat_lit 2254849) ec9403_3318_1_250) ec9403_3318_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_1060 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_250 (nat_lit 2254849) (ec9403_3318_1_1066 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404)) (ec9403_3318_1_1188 I A ec_h2 C H))) (ec9403_3318_1_1062 I A ec_h2 C H ec9403_3318_1_81 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_914 I A ec_h2 C H) (ec9403_3318_1_1064 I A ec_h2 C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec9403_3318_1_1492 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1494 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_976 I A ec_h2 C H) (Nat.add ec9403_3318_1_255 ec9403_3318_1_231) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_984 I A ec_h2 C H ec9403_3318_1_192 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_255 ec9403_3318_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_976 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_137 (nat_lit 2254849) (ec9403_3318_1_982 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019400)) (ec9403_3318_1_1105 I A ec_h2 C H))) (ec9403_3318_1_981 I A ec_h2 C H ec9403_3318_1_9 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_334 (ec9403_3318_1_980 I A ec_h2 C H)) (ec9403_3318_1_1493 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1495 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_976 I A ec_h2 C H) ec9403_3318_1_348 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_976 I A ec_h2 C H) (Nat.add ec9403_3318_1_464 ec9403_3318_1_348) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_976 I A ec_h2 C H) ec9403_3318_1_464 ec9403_3318_1_348 Bool.true Bool.true (ec9403_3318_1_1494 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1496 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_976 I A ec_h2 C H) (Nat.add ec9403_3318_1_464 ec9403_3318_1_348) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1495 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_976 I A ec_h2 C H) ec9403_3318_1_209 Bool.true (nat_lit 2254847) (ec9403_3318_1_984 I A ec_h2 C H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_976 I A ec_h2 C H)) (ec9403_3318_1_1134 I A ec_h2 C H) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1497 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec9403_3318_1_125 (ec9403_3318_1_895 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) (Nat.add ec9403_3318_1_464 ec9403_3318_1_348) ec9403_3318_1_125 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_144 (ec9403_3318_1_118 ec9403_3318_1_9) (ec9403_3318_1_1134 I A ec_h2 C H) (ec9403_3318_1_982 I A ec_h2 C H ec9403_3318_1_9 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_334 (ec9403_3318_1_980 I A ec_h2 C H)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec9403_3318_1_1496 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1498 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1081 I A ec_h2 C H) (Nat.add ec9403_3318_1_265 ec9403_3318_1_370) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_1081 I A ec_h2 C H) ec9403_3318_1_125 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_265 ec9403_3318_1_370 (ec9403_3318_1_1079 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec9403_3318_1_1191 I A ec_h2 C H)) (ec9403_3318_1_1181 I A ec_h2 C H) (ec9403_3318_1_1497 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1499 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1081 I A ec_h2 C H) (Nat.add ec9403_3318_1_640 ec9403_3318_1_518) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1081 I A ec_h2 C H) ec9403_3318_1_640 ec9403_3318_1_518 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_3318_1_1081 I A ec_h2 C H) (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_924 I A ec_h2 C H) ec9403_3318_1_346 ec9403_3318_1_500 (ec9403_3318_1_1079 I A ec_h2 C H ec9403_3318_1_35 (ec9403_3318_1_961 I A ec_h2 C H) ec9403_3318_1_320 (ec9403_3318_1_1180 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_3318_1_1081 I A ec_h2 C H) (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125 ec9403_3318_1_370 ec9403_3318_1_264 (ec9403_3318_1_1181 I A ec_h2 C H) (ec9403_3318_1_1078 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec9403_3318_1_1191 I A ec_h2 C H))) (ec9403_3318_1_925 I A ec_h2 C H)) (ec9403_3318_1_1498 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1500 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9403_3318_1_895 I A ec_h2 C H)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) (Nat.add ec9403_3318_1_640 ec9403_3318_1_518) (ec9403_3318_1_961 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec9403_3318_1_895 I A ec_h2 C H)) (ec9403_3318_1_203 ec9403_3318_1_35) (Nat.mul (nat_lit 2) ec9403_3318_1_368) (ec9403_3318_1_1078 I A ec_h2 C H ec9403_3318_1_35 (ec9403_3318_1_961 I A ec_h2 C H) ec9403_3318_1_320 (ec9403_3318_1_1180 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_1081 I A ec_h2 C H) (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_368 (nat_lit 2) (ec9403_3318_1_1079 I A ec_h2 C H ec9403_3318_1_97 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_987 I A ec_h2 C H) (ec9403_3318_1_1077 I A ec_h2 C H))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec9403_3318_1_1499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1501 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1017 ec9403_3318_1_1130) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1477 I A ec_h2 C n H (ec9403_3318_1_1491 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1502 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) ec9403_3318_1_1187 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add ec9403_3318_1_1157 ec9403_3318_1_1187) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H ec9403_3318_1_1157 ec9403_3318_1_1187 Bool.true Bool.true (ec9403_3318_1_1501 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1514 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec9403_3318_1_1199 I A ec_h0 ec_h2 C n H h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1516 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → Not (@LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_602 I A C H)) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_602 I A C H))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) (Nat.add ec9403_3318_1_1131 ec9403_3318_1_1184) (ec9403_3318_1_1485 I A C n H (ec9403_3318_1_1458 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1456 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1386 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1119 I A C n H ec9403_3318_1_969 Bool.false (nat_lit 127) (ec9403_3318_1_1401 I A C n H (ec9403_3318_1_88 (nat_lit 3) (ec9403_3318_1_1505 I A C H) (ec9403_3318_1_605 I A C H) (ec9403_3318_1_1514 I A ec_h0 ec_h2 C n H h) (ec9403_3318_1_1241 I A ec_h2 C H (ec9403_3318_1_1509 I A ec_h2 C H ec9403_3318_1_1085 ec9403_3318_1_1090 Bool.true Bool.true (ec9403_3318_1_1509 I A ec_h2 C H ec9403_3318_1_880 ec9403_3318_1_1021 Bool.true Bool.false (ec9403_3318_1_1509 I A ec_h2 C H ec9403_3318_1_810 ec9403_3318_1_519 Bool.true Bool.true (ec9403_3318_1_1510 I A ec_h2 C H ec9403_3318_1_806 Bool.true (nat_lit 2) (ec9403_3318_1_1507 I A ec_h2 C H (ec9403_3318_1_1505 I A C H) (ec9403_3318_1_1506 I A ec_h2 C H) ec9403_3318_1_574 ec9403_3318_1_599 (ec9403_3318_1_1511 I A ec_h2 C H ec9403_3318_1_295 (ec9403_3318_1_1505 I A C H) (ec9403_3318_1_1076 I A ec_h2 C H) (ec9403_3318_1_1207 I A ec_h2 C H)) (ec9403_3318_1_1142 I A ec_h2 C H ec9403_3318_1_363 (ec9403_3318_1_1506 I A ec_h2 C H) (ec9403_3318_1_1094 I A ec_h2 C H) (ec9403_3318_1_1204 I A ec_h2 C H)) (ec9403_3318_1_1515 I A ec_h2 C H h_1))) (ec9403_3318_1_1510 I A ec_h2 C H ec9403_3318_1_489 Bool.true (nat_lit 1099511627768) (ec9403_3318_1_1507 I A ec_h2 C H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 (nat_lit 0) ec9403_3318_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_1140 I A ec_h2 C H)) (ec9403_3318_1_1227 I A ec_h2 C H) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec9403_3318_1_1444 I A ec_h2 C H)) (ec9403_3318_1_1467 I A ec_h2 C H (ec9403_3318_1_1473 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1507 I A ec_h2 C H (ec9403_3318_1_1503 A ec_h2) (ec9403_3318_1_1508 I A ec_h2 C H) ec9403_3318_1_575 ec9403_3318_1_614 (ec9403_3318_1_1148 I A ec_h2 C H (ec9403_3318_1_1504 A ec_h2) ec9403_3318_1_556 (nat_lit 4) (ec9403_3318_1_1511 I A ec_h2 C H ec9403_3318_1_208 (ec9403_3318_1_1504 A ec_h2) (ec9403_3318_1_1069 I A ec_h2 C H) (ec9403_3318_1_1211 I A ec_h2 C H))) (ec9403_3318_1_1203 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec9403_3318_1_1508 I A ec_h2 C H) (ec9403_3318_1_1503 A ec_h2) (ec9403_3318_1_1403 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1430 I A ec_h2 C n H (ec9403_3318_1_1502 I A ec_h2 C n H (ec9403_3318_1_1487 I A ec_h0 ec_h2 C n H h (ec9403_3318_1_1513 I A ec_h2 C n H ec9403_3318_1_1074 ec9403_3318_1_1088 Bool.true Bool.false (ec9403_3318_1_1513 I A ec_h2 C n H ec9403_3318_1_913 ec9403_3318_1_993 Bool.true Bool.false (ec9403_3318_1_1512 I A ec_h2 C n H ec9403_3318_1_896 Bool.true (nat_lit 255) (ec9403_3318_1_1375 I A ec_h2 C n H (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec9403_3318_1_1505 I A C H) (ec9403_3318_1_1506 I A ec_h2 C H) (ec9403_3318_1_1515 I A ec_h2 C H h_1) (ec9403_3318_1_1514 I A ec_h0 ec_h2 C n H h)))) (ec9403_3318_1_1463 I A ec_h0 ec_h2 C n H h)) (ec9403_3318_1_1513 I A ec_h2 C n H ec9403_3318_1_1012 ec9403_3318_1_959 Bool.false Bool.false (ec9403_3318_1_1512 I A ec_h2 C n H ec9403_3318_1_1008 Bool.false (nat_lit 255) (ec9403_3318_1_1419 I A ec_h2 C n H (ec9403_3318_1_88 (nat_lit 1) (ec9403_3318_1_1506 I A ec_h2 C H) (ec9403_3318_1_1508 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec9403_3318_1_1505 I A C H) (ec9403_3318_1_1506 I A ec_h2 C H) ((ec9403_3318_1_580 I A C H).1 (ec9403_3318_1_201 I A C ec9403_3318_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 6))).1 (ec9403_3318_1_499 I A ec_h0 ec_h2 C n H h)) (ec9403_3318_1_1515 I A ec_h2 C H h_1)) (ec9403_3318_1_1500 I A ec_h0 ec_h2 C n H h)))) (ec9403_3318_1_1392 I A ec_h0 ec_h2 C n H h)))))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1517 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_602 I A C H) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_602 I A C H)) (ec9403_3318_1_1516 I A ec_h0 ec_h2 C n H h)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec1702_3440_1_453 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_460 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_473 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_484 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_370

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_511 :
    Nat :=
  ec1702_3440_1_484 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_571 :
    Nat :=
  ec1702_3440_1_473 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_607 :
    Nat :=
  ec1702_3440_1_460 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_622 :
    Nat :=
  ec1702_3440_1_453 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_640 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_648 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_597

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_650 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_651 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_551

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_661 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_597

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_664 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_527

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_667 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_551

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_672 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_527

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_675 :
    Nat :=
  ec1702_3440_1_648 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_689 :
    Nat :=
  ec1702_3440_1_661 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_710 :
    Nat :=
  ec1702_3440_1_672 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_712 :
    Nat :=
  ec1702_3440_1_640 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_723 :
    Nat :=
  ec1702_3440_1_667 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_729 :
    Nat :=
  Nat.mul (nat_lit 425) ec1702_3440_1_571

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_760 :
    Nat :=
  Nat.mul (nat_lit 10) ec1702_3440_1_511

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_763 :
    Nat :=
  ec1702_3440_1_651 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_770 :
    Nat :=
  ec1702_3440_1_650 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_799 :
    Nat :=
  ec1702_3440_1_473 ec1702_3440_1_58

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_802 :
    Nat :=
  ec1702_3440_1_453 ec1702_3440_1_58

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_843 :
    Nat :=
  ec1702_3440_1_460 ec1702_3440_1_78

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_849 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_855 :
    Nat :=
  ec1702_3440_1_664 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_904 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_712

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_908 :
    Nat :=
  ec1702_3440_1_672 ec1702_3440_1_86

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_909 :
    Nat :=
  ec1702_3440_1_484 ec1702_3440_1_206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_911 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_802

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_914 :
    Nat :=
  ec1702_3440_1_648 ec1702_3440_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_939 :
    Nat :=
  ec1702_3440_1_664 ec1702_3440_1_86

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_950 :
    Nat :=
  Nat.mul (nat_lit 1275) ec1702_3440_1_855

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_953 :
    Nat :=
  ec1702_3440_1_640 ec1702_3440_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_955 :
    Nat :=
  ec1702_3440_1_650 ec1702_3440_1_8

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_960 :
    Nat :=
  ec1702_3440_1_473 ec1702_3440_1_189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_961 :
    Nat :=
  ec1702_3440_1_667 ec1702_3440_1_29

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_962 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_710

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_966 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_689

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_982 :
    Nat :=
  ec1702_3440_1_661 ec1702_3440_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_986 :
    Nat :=
  Nat.mul (nat_lit 2061) ec1702_3440_1_770

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1000 :
    Nat :=
  ec1702_3440_1_453 ec1702_3440_1_189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1003 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_723

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1008 :
    Nat :=
  Nat.mul (nat_lit 6) ec1702_3440_1_799

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1011 :
    Nat :=
  Nat.mul (nat_lit 1275) ec1702_3440_1_763

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1013 :
    Nat :=
  Nat.mul (nat_lit 2093) ec1702_3440_1_675

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1040 :
    Nat :=
  ec1702_3440_1_125 ec1702_3440_1_849

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1045 :
    Nat :=
  ec1702_3440_1_648 ec1702_3440_1_199

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1082 :
    Nat :=
  ec1702_3440_1_650 ec1702_3440_1_243

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1087 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_961

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1091 :
    Nat :=
  Nat.add ec1702_3440_1_939 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1096 :
    Nat :=
  ec1702_3440_1_651 ec1702_3440_1_258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1099 :
    Nat :=
  ec1702_3440_1_664 ec1702_3440_1_232

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1104 :
    Nat :=
  ec1702_3440_1_667 ec1702_3440_1_258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1105 :
    Nat :=
  Nat.add ec1702_3440_1_955 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1111 :
    Nat :=
  Nat.add ec1702_3440_1_914 (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1125 :
    Nat :=
  ec1702_3440_1_640 ec1702_3440_1_243

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1126 :
    Nat :=
  ec1702_3440_1_661 ec1702_3440_1_199

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1133 :
    Nat :=
  ec1702_3440_1_672 ec1702_3440_1_232

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1149 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 58)) ec1702_3440_1_1003

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1150 :
    Nat :=
  ec1702_3440_1_82 ec1702_3440_1_904

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1151 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 44)) ec1702_3440_1_966

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1155 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 122)) ec1702_3440_1_962

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1173 :
    Nat :=
  ec1702_3440_1_640 ec1702_3440_1_334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1179 :
    Nat :=
  Nat.mul (nat_lit 9) ec1702_3440_1_1133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1183 :
    Nat :=
  ec1702_3440_1_672 ec1702_3440_1_359

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1189 :
    Nat :=
  ec1702_3440_1_651 ec1702_3440_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1191 :
    Nat :=
  Nat.mul (nat_lit 64) ec1702_3440_1_1125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1199 :
    Nat :=
  Nat.mul (nat_lit 19) ec1702_3440_1_1104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1211 :
    Nat :=
  ec1702_3440_1_661 ec1702_3440_1_373

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1214 :
    Nat :=
  ec1702_3440_1_667 ec1702_3440_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1220 :
    Nat :=
  Nat.mul (nat_lit 64) ec1702_3440_1_1126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1226 :
    Nat :=
  ec1702_3440_1_45 ec1702_3440_1_1105

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1229 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_1091

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1232 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_1087

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1238 :
    Nat :=
  ec1702_3440_1_45 ec1702_3440_1_1111

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1248 :
    Nat :=
  Nat.mul (nat_lit 32) ec1702_3440_1_1211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1257 :
    Nat :=
  Nat.mul (nat_lit 32) ec1702_3440_1_1173

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1267 :
    Nat :=
  Nat.mul (nat_lit 64) ec1702_3440_1_1189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1275 :
    Nat :=
  Nat.mul (nat_lit 128) ec1702_3440_1_1183

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1314

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1357 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1314

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1365 :
    Nat :=
  Nat.add ec1702_3440_1_760 ec1702_3440_1_843

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1366 :
    Nat :=
  ec1702_3440_1_1356 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1394 :
    Nat :=
  Nat.add ec1702_3440_1_909 ec1702_3440_1_607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1405 :
    Nat :=
  ec1702_3440_1_1357 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1445 :
    Nat :=
  Nat.add ec1702_3440_1_729 ec1702_3440_1_911

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1451 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1469 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1514 :
    Nat :=
  Nat.add ec1702_3440_1_1096 ec1702_3440_1_723

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1534 :
    Nat :=
  Nat.add ec1702_3440_1_1082 ec1702_3440_1_712

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1541 :
    Nat :=
  Nat.add ec1702_3440_1_1045 ec1702_3440_1_689

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1545 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1451

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1546 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1549 :
    Nat :=
  Nat.add ec1702_3440_1_1099 ec1702_3440_1_710

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1551 :
    Nat :=
  Nat.add ec1702_3440_1_1008 ec1702_3440_1_1000

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1552 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1570 :
    Nat :=
  ec1702_3440_1_150 ec1702_3440_1_1445

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1571 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1509

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1572 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1509

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1595 :
    Nat :=
  ec1702_3440_1_1571 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1607 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1614 :
    Nat :=
  ec1702_3440_1_1572 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1616 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1626 :
    Nat :=
  ec1702_3440_1_161 ec1702_3440_1_1534

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1627 :
    Nat :=
  ec1702_3440_1_80 ec1702_3440_1_1545

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1630 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1151)) ec1702_3440_1_1549

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1640 :
    Nat :=
  ec1702_3440_1_161 ec1702_3440_1_1541

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1654 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1215)) ec1702_3440_1_1514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1657 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_1551

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1659 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1614

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1665 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_531

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1689 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1690 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_1616

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1692 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_531

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1695 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1724 :
    Nat :=
  Nat.add ec1702_3440_1_986 ec1702_3440_1_1257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1726 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_260

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1729 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_747

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1733 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1665

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1742 :
    Nat :=
  Nat.add ec1702_3440_1_950 ec1702_3440_1_1275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1749 :
    Nat :=
  Nat.add ec1702_3440_1_1013 ec1702_3440_1_1248

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1750 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1692

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1760 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_747

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1761 :
    Nat :=
  Nat.add ec1702_3440_1_1267 ec1702_3440_1_1011

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1764 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_260

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1766 :
    Nat :=
  ec1702_3440_1_22 ec1702_3440_1_1659

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1807 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_949

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1809 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1814 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_1764

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1815 :
    Nat :=
  Nat.add ec1702_3440_1_1232 ec1702_3440_1_1149

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1817 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_335

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1821 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_1729

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1825 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_949

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1844 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1809

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1855 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1817

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1865 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_633

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1884 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_1130

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1885 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_633

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1888 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  ec1702_3440_1_605 ec1702_3440_1_1622

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1890 :
    Nat :=
  Nat.add ec1702_3440_1_1365 ec1702_3440_1_1040

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1893 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1856 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec1702_3440_1_1856 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_1856 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1908 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 d t :=
  ec1702_3440_1_525 ec1702_3440_1_1622

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1912 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  ec1702_3440_1_516 ec1702_3440_1_1622

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1921 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_1902 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_1902 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_1902 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_1902

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1923 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_1174

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1925 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_752

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1929 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_1902 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec1702_3440_1_1902

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1954 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_1174

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1965 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_1953 I A C) (ec1702_3440_1_1953 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1953 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1972 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_934

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1977 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_934

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1999 :
    Nat :=
  ec1702_3440_1_1357 ec1702_3440_1_1261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2006 :
    Nat :=
  ec1702_3440_1_1356 ec1702_3440_1_1261

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2016 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1794 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1794) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_249 d) :=
  ec1702_3440_1_390 ec1702_3440_1_1794

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2028 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1794 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec1702_3440_1_249 ec1702_3440_1_1794) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_249 d) :=
  ec1702_3440_1_326 ec1702_3440_1_1794

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2041 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_1046

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2042 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_1046

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2047 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1977

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2057 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_1972

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2076 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_1999

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2077 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_540 (ec1702_3440_1_1830 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2084 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_379 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_547 (ec1702_3440_1_1830 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2087 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_628 (ec1702_3440_1_1830 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2088 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_379 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_624 (ec1702_3440_1_1830 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2095 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_1203

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2097 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2085 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2085 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2085 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2114 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_1203

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2118 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2085 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2085 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2085 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2085 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2124 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2085 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2085 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2085 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2144 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) d t :=
  fun (n : Real) ↦ ec1702_3440_1_609 (ec1702_3440_1_1897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2147 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_1274

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2157 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_1274

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2160 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2161 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2167 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_277 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2176 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_370 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2180 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) ec1702_3440_1_371 (ec1702_3440_1_1897 n) :=
  fun (n : Real) ↦ ec1702_3440_1_576 (ec1702_3440_1_1897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2195 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_371 d) :=
  fun (n : Real) ↦ ec1702_3440_1_621 (ec1702_3440_1_1897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2196 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_371 d) :=
  fun (n : Real) ↦ ec1702_3440_1_618 (ec1702_3440_1_1897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2197 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2199 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_277 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2202 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_370 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2212 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2191 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2191 I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2191 I A C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2191 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2218 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2169 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2169 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2169 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2169 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2230 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2169 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2169 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2169 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2169 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2246 :
    Nat :=
  Nat.add ec1702_3440_1_1229 ec1702_3440_1_1630

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2250 :
    Nat :=
  Nat.add ec1702_3440_1_1226 ec1702_3440_1_1626

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2254 :
    Nat :=
  Nat.add ec1702_3440_1_1238 ec1702_3440_1_1640

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2256 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_1346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2258 :
    Nat :=
  Nat.mul (nat_lit 6) ec1702_3440_1_2147

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2264 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_1346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2275 :
    Nat :=
  Nat.add ec1702_3440_1_1749 ec1702_3440_1_1151

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2278 :
    Nat :=
  Nat.add ec1702_3440_1_1742 ec1702_3440_1_1155

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2279 :
    Nat :=
  Nat.add ec1702_3440_1_1724 ec1702_3440_1_1150

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2285 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_2272 I A ec_h0 C) (ec1702_3440_1_2272 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_2272 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2303 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_1368

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2310 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_1368

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2339 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2303

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2361 :
    Nat :=
  ec1702_3440_1_1571 ec1702_3440_1_1442

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2363 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec1702_3440_1_2332 I A ec_h0 C) (ec1702_3440_1_2332 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_2332 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2366 :
    Nat :=
  ec1702_3440_1_1572 ec1702_3440_1_1442

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2382 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_342 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2384 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 d t :=
  ec1702_3440_1_782 ec1702_3440_1_2089

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2386 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_589 d) :=
  ec1702_3440_1_835 ec1702_3440_1_2089

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_589 d) :=
  ec1702_3440_1_790 ec1702_3440_1_2089

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2394 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 ec1702_3440_1_589 ec1702_3440_1_2089 :=
  ec1702_3440_1_858 ec1702_3440_1_2089

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2396 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2403 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_342 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2405 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) ec1702_3440_1_342 (ec1702_3440_1_2132 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2427 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2380 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2380 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_2380

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2431 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2380 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec1702_3440_1_2380

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2433 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2381 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2381 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2381 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2436 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2381 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2381 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2437 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) d t :=
  fun (n : Real) ↦ ec1702_3440_1_540 (ec1702_3440_1_2200 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2441 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2380 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2380 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2380 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2380

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2442 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2380 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_2380

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2446 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2380 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2380 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2380

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2447 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_379 d) :=
  fun (n : Real) ↦ ec1702_3440_1_547 (ec1702_3440_1_2200 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2451 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) ec1702_3440_1_379 (ec1702_3440_1_2200 n) :=
  fun (n : Real) ↦ ec1702_3440_1_628 (ec1702_3440_1_2200 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2456 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2381 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2381 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2381 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2461 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_379 d) :=
  fun (n : Real) ↦ ec1702_3440_1_624 (ec1702_3440_1_2200 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2468 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 d t :=
  ec1702_3440_1_521 ec1702_3440_1_2221

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 d t :=
  ec1702_3440_1_540 ec1702_3440_1_2228

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2479 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2450 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2450 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2450 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2480 :
    Nat :=
  Nat.add ec1702_3440_1_1469 ec1702_3440_1_1692

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2482 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2450 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2450 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2450 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2450 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_379 d) :=
  ec1702_3440_1_547 ec1702_3440_1_2228

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2486 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_345 d) :=
  ec1702_3440_1_543 ec1702_3440_1_2221

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2489 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2450 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2450 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2450 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2508 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_345 d) :=
  ec1702_3440_1_518 ec1702_3440_1_2221

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2511 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 ec1702_3440_1_345 ec1702_3440_1_2221 :=
  ec1702_3440_1_507 ec1702_3440_1_2221

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 ec1702_3440_1_379 ec1702_3440_1_2228 :=
  ec1702_3440_1_628 ec1702_3440_1_2228

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2521 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_379 d) :=
  ec1702_3440_1_624 ec1702_3440_1_2228

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2525 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_2504

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2526 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2518 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2518 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec1702_3440_1_2518

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2528 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2518 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2518 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec1702_3440_1_2518

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2533 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2504 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec1702_3440_1_2504

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2540 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2504 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec1702_3440_1_2504 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec1702_3440_1_2504 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_2504

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2548 :
    Nat :=
  Nat.add ec1702_3440_1_1825 ec1702_3440_1_1366

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2583 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_591 (ec1702_3440_1_2318 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2590 :
    Nat :=
  ec1702_3440_1_80 ec1702_3440_1_2480

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2591 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_516 (ec1702_3440_1_2318 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2592 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_605 (ec1702_3440_1_2318 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2593 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_525 (ec1702_3440_1_2318 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2600 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_545 (ec1702_3440_1_2293 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2601 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_509 (ec1702_3440_1_2293 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2602 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_312 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_588 (ec1702_3440_1_2293 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2603 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_569 (ec1702_3440_1_2293 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2613 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2586 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_2586 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2623 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2586 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2586 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2586 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2586 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2658 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_2548

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2677 :
    Nat :=
  Nat.add ec1702_3440_1_1552 ec1702_3440_1_1807

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2699 :
    Nat :=
  Nat.add ec1702_3440_1_1761 ec1702_3440_1_1654

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2701 :
    Nat :=
  Nat.add ec1702_3440_1_1733 ec1702_3440_1_1690

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2710 :
    Nat :=
  Nat.add ec1702_3440_1_1821 ec1702_3440_1_1607

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2711 :
    Nat :=
  Nat.add ec1702_3440_1_1665 ec1702_3440_1_1760

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2712 :
    Nat :=
  Nat.add ec1702_3440_1_1595 ec1702_3440_1_1817

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2717 :
    Nat :=
  Nat.add ec1702_3440_1_1405 ec1702_3440_1_2006

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2718 :
    Nat :=
  Nat.add ec1702_3440_1_2006 ec1702_3440_1_1366

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2736 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_2677

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2741 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2747 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2754 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_356 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2755 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2757 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2758 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_318 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2759 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_318 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2764 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_356 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2775 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2431)) ec1702_3440_1_2717

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2777 :
    Nat :=
  ec1702_3440_1_22 ec1702_3440_1_2712

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2778 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_2711

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2781 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2771 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2771 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2771 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2782 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2763 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2763 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2785 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2771 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2771 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2786 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2771 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2771 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2771 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2789 :
    Nat :=
  ec1702_3440_1_125 ec1702_3440_1_2701

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2790 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2763 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2763 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2763 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2792 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2763 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2763 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2763 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2872 :
    Nat :=
  Nat.add ec1702_3440_1_1844 ec1702_3440_1_1814

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2896 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) ec1702_3440_1_319 (ec1702_3440_1_2732 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2904 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_319 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2909 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_319 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2912 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2916 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2910 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2910 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2910 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2920 :
    Nat :=
  ec1702_3440_1_143 ec1702_3440_1_2872

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2958 :
    Nat :=
  Nat.add ec1702_3440_1_2076 ec1702_3440_1_1884

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2960 :
    Nat :=
  Nat.add ec1702_3440_1_1865 ec1702_3440_1_2042

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2963 :
    Nat :=
  Nat.add ec1702_3440_1_1885 ec1702_3440_1_2047

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2969 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_311 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2972 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1268 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_2618 I A ec_h0 C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1268 I A C) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2618 I A ec_h0 C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_1268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_2618 I A ec_h0 C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_1268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2618 I A ec_h0 C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1268 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_2618 I A ec_h0 C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1268 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_2618 I A ec_h0 C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_2618 I A ec_h0 C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_2618 I A ec_h0 C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1268 I A C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_2618 I A ec_h0 C) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_2618 I A ec_h0 C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2618 I A ec_h0 C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2618 I A ec_h0 C)))))))))))))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_1268 I A C) (ec1702_3440_1_2618 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2973 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_525 (ec1702_3440_1_2863 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2974 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_591 (ec1702_3440_1_2863 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2976 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_605 (ec1702_3440_1_2863 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2978 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2981 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2984 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_311 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2985 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_516 (ec1702_3440_1_2863 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2987 :
    Nat :=
  Nat.add ec1702_3440_1_2057 ec1702_3440_1_1925

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2989 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2971 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2971 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2971 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2990 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2971 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2971 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2971 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2993 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2977 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2977 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2977 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2977 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2998 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2977 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_2977 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3000 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2971 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2971 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3002 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_2958

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3005 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_2963

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3015 :
    Nat :=
  Nat.add ec1702_3440_1_1695 ec1702_3440_1_2366

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3033 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_2987

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3041 :
    Nat :=
  Nat.add ec1702_3440_1_1809 ec1702_3440_1_2310

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3042 :
    Nat :=
  Nat.add ec1702_3440_1_2339 ec1702_3440_1_1726

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3054 :
    Nat :=
  ec1702_3440_1_162 ec1702_3440_1_3015

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3066 :
    Nat :=
  Nat.add ec1702_3440_1_2147 ec1702_3440_1_1977

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3068 :
    Nat :=
  Nat.add ec1702_3440_1_2041 ec1702_3440_1_2114

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3073 :
    Nat :=
  ec1702_3440_1_162 ec1702_3440_1_3041

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3081 :
    Nat :=
  Nat.add ec1702_3440_1_1627 ec1702_3440_1_2590

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3087 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3068

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3089 :
    Nat :=
  ec1702_3440_1_33 ec1702_3440_1_3066

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3110 :
    Nat :=
  Nat.add ec1702_3440_1_2710 ec1702_3440_1_1546

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3134 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) ec1702_3440_1_551 (ec1702_3440_1_3011 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3136 :
    Nat :=
  Nat.add ec1702_3440_1_2258 ec1702_3440_1_2095

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3139 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_551 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3140 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_551 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3141 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10476) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10476) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10476) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3146 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3138 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3138 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_3138 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3152 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3138 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3153 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3138 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3156 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3138 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3138 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3138 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3138 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3157 :
    Nat :=
  ec1702_3440_1_97 ec1702_3440_1_3110

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3158 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3138 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3138 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3166 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3136

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3168 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3169 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_527 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3170 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2971 I A C) ec1702_3440_1_306 ec1702_3440_1_515 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_2971 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec1702_3440_1_306) (Nat.mul n ec1702_3440_1_515) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2989 I A C ec1702_3440_1_306 ec1702_3440_1_515

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3173 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3180 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10732) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10732) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10732) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_527 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3182 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3179 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3179 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3179 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3185 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3179 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3187 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3179 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3179 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3191 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3179 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3179 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3179 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3210 :
    Nat :=
  Nat.add ec1702_3440_1_2361 ec1702_3440_1_2157

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3231 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 ec1702_3440_1_214 ec1702_3440_1_1239 :=
  ec1702_3440_1_1908 ec1702_3440_1_214 ec1702_3440_1_167 ec1702_3440_1_1239 ec1702_3440_1_1892

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3235 :
    Nat :=
  Nat.add ec1702_3440_1_1766 ec1702_3440_1_2777

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3245 :
    Nat :=
  ec1702_3440_1_162 ec1702_3440_1_3210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3252 :
    Nat :=
  Nat.add ec1702_3440_1_1954 ec1702_3440_1_2718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3271 :
    Nat :=
  ec1702_3440_1_100 ec1702_3440_1_3252

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3298 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) ec1702_3440_1_385 (ec1702_3440_1_3234 n) :=
  fun (n : Real) ↦ ec1702_3440_1_591 (ec1702_3440_1_3234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3301 :
    ∀ (n : Real) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec1702_3440_1_385 (Nat.add k (Nat.mul (Nat.succ n_1) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  fun (n : Real) ↦ ec1702_3440_1_526 (ec1702_3440_1_3234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3303 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) d t :=
  fun (n : Real) ↦ ec1702_3440_1_525 (ec1702_3440_1_3234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3309 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (n : Real) ↦ ec1702_3440_1_516 (ec1702_3440_1_3234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3311 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (n : Real) ↦ ec1702_3440_1_605 (ec1702_3440_1_3234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3314 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3300 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3320 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3300 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3300 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3325 :
    ∀ (n y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3300 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3300 n) y l → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3300 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3361 :
    Nat :=
  Nat.add ec1702_3440_1_3042 ec1702_3440_1_1689

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3378 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) ec1702_3440_1_259 (ec1702_3440_1_1256 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2077 I A C n ec1702_3440_1_259 (ec1702_3440_1_502 I A C) (ec1702_3440_1_1256 n) (ec1702_3440_1_2087 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3390 :
    Nat :=
  ec1702_3440_1_162 ec1702_3440_1_3361

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3467 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) ec1702_3440_1_206 (ec1702_3440_1_1392 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2161 I A C ec1702_3440_1_206 ec1702_3440_1_466 (ec1702_3440_1_1392 I A C) (ec1702_3440_1_2197 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3470 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) ec1702_3440_1_270 (ec1702_3440_1_1653 n) :=
  fun (n : Real) ↦ ec1702_3440_1_2144 n ec1702_3440_1_270 n (ec1702_3440_1_1653 n) (ec1702_3440_1_2180 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3471 :
    Nat :=
  Nat.add ec1702_3440_1_2256 ec1702_3440_1_2960

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3485 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) ec1702_3440_1_51 ec1702_3440_1_695 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C) ec1702_3440_1_51 (ec1702_3440_1_1412 I A C) ec1702_3440_1_695 (ec1702_3440_1_2160 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3497 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3471

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3503 :
    Nat :=
  Nat.add ec1702_3440_1_2778 ec1702_3440_1_2736

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3516 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_591 (ec1702_3440_1_3452 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3518 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_605 (ec1702_3440_1_3452 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3519 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_516 (ec1702_3440_1_3452 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3523 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_525 (ec1702_3440_1_3452 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3527 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3515 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3515 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3529 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3515 I ec_h0 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3515 I ec_h0 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3515 I ec_h0 n) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3515 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3535 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3515 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3515 I ec_h0 n) y l → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3515 I ec_h0 n) (Nat.add k l) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3515 I ec_h0 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3576 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 ec1702_3440_1_332 ec1702_3440_1_1658 :=
  ec1702_3440_1_2384 ec1702_3440_1_332 ec1702_3440_1_167 ec1702_3440_1_1658 ec1702_3440_1_2394

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3583 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) ec1702_3440_1_189 (ec1702_3440_1_1260 n) :=
  fun (n : Real) ↦ ec1702_3440_1_2396 n ec1702_3440_1_189 (ec1702_3440_1_1287 n) (ec1702_3440_1_1260 n) (ec1702_3440_1_2405 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 ec1702_3440_1_1622 ec1702_3440_1_96 ec1702_3440_1_581 :=
  ec1702_3440_1_1908 ec1702_3440_1_96 ec1702_3440_1_182 ec1702_3440_1_581 ec1702_3440_1_3231

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3601 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) ec1702_3440_1_259 (ec1702_3440_1_1277 n) :=
  fun (n : Real) ↦ ec1702_3440_1_2437 n ec1702_3440_1_259 ec1702_3440_1_1332 (ec1702_3440_1_1277 n) (ec1702_3440_1_2451 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 ec1702_3440_1_229 ec1702_3440_1_1299 :=
  ec1702_3440_1_2468 ec1702_3440_1_229 ec1702_3440_1_1342 ec1702_3440_1_1299 ec1702_3440_1_2511

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 ec1702_3440_1_259 ec1702_3440_1_1294 :=
  ec1702_3440_1_2478 ec1702_3440_1_259 ec1702_3440_1_1332 ec1702_3440_1_1294 ec1702_3440_1_2512

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3628 :
    ∀ (n : Real) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) ec1702_3440_1_1115 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) ec1702_3440_1_1808 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) (Nat.add ec1702_3440_1_1115 ec1702_3440_1_1808) (Bool.or s t) :=
  fun (n : Real) ↦ ec1702_3440_1_3314 n ec1702_3440_1_1115 ec1702_3440_1_1808

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3631 :
    Nat :=
  Nat.add ec1702_3440_1_3157 ec1702_3440_1_2789

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3649 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) ec1702_3440_1_201 (ec1702_3440_1_1837 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2601 I A C ec1702_3440_1_201 ec1702_3440_1_466 (ec1702_3440_1_1837 I A C) (ec1702_3440_1_2603 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3650 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) ec1702_3440_1_214 (ec1702_3440_1_1835 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2593 I A C ec1702_3440_1_214 ec1702_3440_1_466 (ec1702_3440_1_1835 I A C) (ec1702_3440_1_2583 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3683 :
    Nat :=
  Nat.add ec1702_3440_1_3005 ec1702_3440_1_3087

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3684 :
    Nat :=
  Nat.add ec1702_3440_1_2775 ec1702_3440_1_3271

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3687 :
    Nat :=
  Nat.add ec1702_3440_1_3073 ec1702_3440_1_3054

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3689 :
    Nat :=
  Nat.add ec1702_3440_1_2920 ec1702_3440_1_3235

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3698 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_1830 I A C n) ec1702_3440_1_90 ec1702_3440_1_720 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2077 I A C n ec1702_3440_1_90 (ec1702_3440_1_60 n) ec1702_3440_1_720 (ec1702_3440_1_3378 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3720 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2052) ec1702_3440_1_277 (ec1702_3440_1_1957 I A C)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_277 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2199 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2052)) (ec1702_3440_1_3485 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3728 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) ec1702_3440_1_217 (ec1702_3440_1_2022 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2747 I A C ec1702_3440_1_217 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2022 I A C) (ec1702_3440_1_2755 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3730 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) ec1702_3440_1_246 (ec1702_3440_1_2024 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2757 I A C ec1702_3440_1_246 (ec1702_3440_1_502 I A C) (ec1702_3440_1_2024 I A C) (ec1702_3440_1_2741 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3751 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C) ec1702_3440_1_78 ec1702_3440_1_859 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2161 I A C ec1702_3440_1_78 (ec1702_3440_1_331 I A C) ec1702_3440_1_859 (ec1702_3440_1_3467 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3777 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n) ec1702_3440_1_43 ec1702_3440_1_738 :=
  fun (n : Real) ↦ ec1702_3440_1_2144 n ec1702_3440_1_43 (ec1702_3440_1_1037 n) ec1702_3440_1_738 (ec1702_3440_1_3470 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3800 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) ec1702_3440_1_248 (ec1702_3440_1_1916 n) :=
  fun (n : Real) ↦ ec1702_3440_1_2912 n ec1702_3440_1_248 (ec1702_3440_1_1287 n) (ec1702_3440_1_1916 n) (ec1702_3440_1_2896 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3809 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_516 (ec1702_3440_1_3788 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3812 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_591 (ec1702_3440_1_3788 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3813 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_605 (ec1702_3440_1_3788 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3814 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_525 (ec1702_3440_1_3788 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3816 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3811 I ec_h0 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3811 I ec_h0 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3811 I ec_h0 n) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3811 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3817 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3811 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3811 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3822 :
    Nat :=
  Nat.add ec1702_3440_1_3002 ec1702_3440_1_3503

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3829 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3831 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13784) ec1702_3440_1_342 (ec1702_3440_1_2132 n) ec1702_3440_1_58 ec1702_3440_1_756 :=
  fun (n : Real) ↦ ec1702_3440_1_2396 n ec1702_3440_1_58 (ec1702_3440_1_60 n) ec1702_3440_1_756 (ec1702_3440_1_3583 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3832 :
    Nat :=
  Nat.add ec1702_3440_1_3390 ec1702_3440_1_3245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3833 :
    Nat :=
  Nat.add ec1702_3440_1_3089 ec1702_3440_1_3497

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3836 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 (ec1702_3440_1_2200 n) ec1702_3440_1_90 (ec1702_3440_1_455 n) :=
  fun (n : Real) ↦ ec1702_3440_1_2437 n ec1702_3440_1_90 ec1702_3440_1_306 (ec1702_3440_1_455 n) (ec1702_3440_1_3601 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3854 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) ec1702_3440_1_214 (ec1702_3440_1_2539 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_2973 I ec_h0 ec1702_3440_1_214 ec1702_3440_1_466 (ec1702_3440_1_2539 I ec_h0) (ec1702_3440_1_2974 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec1702_3440_1_379 ec1702_3440_1_2228 ec1702_3440_1_90 ec1702_3440_1_720 :=
  ec1702_3440_1_2478 ec1702_3440_1_90 ec1702_3440_1_165 ec1702_3440_1_720 ec1702_3440_1_3617

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3858 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec1702_3440_1_345 ec1702_3440_1_2221 ec1702_3440_1_74 ec1702_3440_1_795 :=
  ec1702_3440_1_2468 ec1702_3440_1_74 ec1702_3440_1_182 ec1702_3440_1_795 ec1702_3440_1_3613

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3859 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) ec1702_3440_1_223 (ec1702_3440_1_1967 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2978 I A C ec1702_3440_1_223 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_1967 I A C) (ec1702_3440_1_2981 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 ec1702_3440_1_245 ec1702_3440_1_1301 :=
  ec1702_3440_1_2384 ec1702_3440_1_245 ec1702_3440_1_182 ec1702_3440_1_1301 ec1702_3440_1_3576

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3871 :
    Nat :=
  Nat.add ec1702_3440_1_2658 ec1702_3440_1_3684

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3891 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec1702_3440_1_370 (ec1702_3440_1_1899 I A C)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_370 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2176 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec1702_3440_1_3751 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3897 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3898 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3899 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1314 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3900 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1314 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3902 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3903 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3905 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec1702_3440_1_371 (ec1702_3440_1_1897 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_371 (nat_lit 1)) :=
  fun (n : Real) ↦ ec1702_3440_1_2195 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec1702_3440_1_3777 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3906 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3907 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3908 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3909 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3910 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3901 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3901 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3911 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C) ec1702_3440_1_101 (ec1702_3440_1_1427 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2601 I A C ec1702_3440_1_101 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1427 I A C) (ec1702_3440_1_3649 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3912 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_2293 I A C)) (ec1702_3440_1_331 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312 ec1702_3440_1_101) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2600 I A C ec1702_3440_1_101 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1427 I A C) (ec1702_3440_1_3649 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3913 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2318 I A C) ec1702_3440_1_96 (ec1702_3440_1_1415 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2593 I A C ec1702_3440_1_96 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1415 I A C) (ec1702_3440_1_3650 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3915 :
    Nat :=
  Nat.add ec1702_3440_1_3033 ec1702_3440_1_3683

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3926 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec1702_3440_1_3126 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec1702_3440_1_2961 I A ec_h0 C))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_2961 I A ec_h0 C) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec1702_3440_1_2961 I A ec_h0 C) ec1702_3440_1_306 Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3930 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) ec1702_3440_1_387 ec1702_3440_1_2326 :=
  fun (n : Real) ↦ ec1702_3440_1_3141 n ec1702_3440_1_387 (ec1702_3440_1_1373 n) ec1702_3440_1_2326 (ec1702_3440_1_3134 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3933 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3937 :
    Nat :=
  Nat.add ec1702_3440_1_3166 ec1702_3440_1_3687

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3941 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n b : Real), (@LE.le.{0} Real Real.instLE (ec1702_3440_1_3940 I A ec_h0 C n) b → False) → @LT.lt.{0} Real Real.instLT b (ec1702_3440_1_3940 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec1702_3440_1_3940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3943 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) ec1702_3440_1_359 ec1702_3440_1_2327 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3168 I A C ec1702_3440_1_359 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2327 (ec1702_3440_1_3173 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3947 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_384 (ec1702_3440_1_3940 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3968 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec1702_3440_1_356 (ec1702_3440_1_2534 I A C) ec1702_3440_1_135 ec1702_3440_1_724 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2747 I A C ec1702_3440_1_135 (ec1702_3440_1_1494 I A C) ec1702_3440_1_724 (ec1702_3440_1_3728 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3971 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44752) ec1702_3440_1_318 (ec1702_3440_1_2530 I A C) ec1702_3440_1_141 ec1702_3440_1_686 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2757 I A C ec1702_3440_1_141 (ec1702_3440_1_1495 I A C) ec1702_3440_1_686 (ec1702_3440_1_3730 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3975 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3977 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_274 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3978 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213696) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213696) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213696) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_274 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3979 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3976 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3976 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3976 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3981 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_584 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3982 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_584 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3985 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3986 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3987 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_3984 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3988 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3984 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3989 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3984 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3991 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3984 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3992 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3984 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3998 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089 ec1702_3440_1_103 ec1702_3440_1_829 :=
  ec1702_3440_1_2384 ec1702_3440_1_103 ec1702_3440_1_165 ec1702_3440_1_829 ec1702_3440_1_3864

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4003 :
    Nat :=
  Nat.add ec1702_3440_1_3081 ec1702_3440_1_3822

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4005 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) ec1702_3440_1_614 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) ec1702_3440_1_614) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_3976 I A ec_h0 C n) ec1702_3440_1_614 Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4012 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) ec1702_3440_1_1246 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.add ec1702_3440_1_1246 l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_3976 I A ec_h0 C n) ec1702_3440_1_1246

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4016 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) ec1702_3440_1_214 (ec1702_3440_1_2650 n) :=
  fun (n : Real) ↦ ec1702_3440_1_3303 n ec1702_3440_1_214 (ec1702_3440_1_1771 n) (ec1702_3440_1_2650 n) (ec1702_3440_1_3298 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4017 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) (ec1702_3440_1_1771 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 ec1702_3440_1_214) :=
  fun (n : Real) ↦ ec1702_3440_1_3311 n ec1702_3440_1_214 (ec1702_3440_1_1771 n) (ec1702_3440_1_2650 n) (ec1702_3440_1_3298 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4018 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec1702_3440_1_319 (ec1702_3440_1_2732 n) ec1702_3440_1_151 ec1702_3440_1_850 :=
  fun (n : Real) ↦ ec1702_3440_1_2912 n ec1702_3440_1_151 (ec1702_3440_1_1373 n) ec1702_3440_1_850 (ec1702_3440_1_3800 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4053 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_321 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4054 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_321 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4056 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4058 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4059 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4060 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_597 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4061 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4057 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4057 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4057 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4062 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4064 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4057 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4057 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4057 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4065 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_597 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4066 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4067 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4068 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4069 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4071 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4073 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C) ec1702_3440_1_52 ec1702_3440_1_726 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2978 I A C ec1702_3440_1_52 (ec1702_3440_1_1420 I A C) ec1702_3440_1_726 (ec1702_3440_1_3859 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4099 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec1702_3440_1_589 ec1702_3440_1_2089) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_589 (nat_lit 1)) :=
  ec1702_3440_1_2386 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec1702_3440_1_3998

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4100 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_2863 I ec_h0) ec1702_3440_1_96 (ec1702_3440_1_1790 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_2973 I ec_h0 ec1702_3440_1_96 (ec1702_3440_1_1227 I ec_h0) (ec1702_3440_1_1790 I ec_h0) (ec1702_3440_1_3854 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4120 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) ec1702_3440_1_214 (ec1702_3440_1_2689 I ec_h0 n) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_3523 I ec_h0 n ec1702_3440_1_214 (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_2689 I ec_h0 n) (ec1702_3440_1_3516 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4123 :
    Nat :=
  Nat.add ec1702_3440_1_3631 ec1702_3440_1_3871

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4133 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) ec1702_3440_1_258 ec1702_3440_1_1425 :=
  fun (n : Real) ↦ ec1702_3440_1_3141 n ec1702_3440_1_258 ec1702_3440_1_1342 ec1702_3440_1_1425 (ec1702_3440_1_3930 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4145 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10732) ec1702_3440_1_527 (ec1702_3440_1_3036 I A C) ec1702_3440_1_232 ec1702_3440_1_1421 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3168 I A C ec1702_3440_1_232 ec1702_3440_1_1342 ec1702_3440_1_1421 (ec1702_3440_1_3943 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4160 :
    Nat :=
  Nat.add ec1702_3440_1_3689 ec1702_3440_1_3915

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4161 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec1702_3440_1_311 (ec1702_3440_1_2876 I A C)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_311 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_2969 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 565444736)) (ec1702_3440_1_4073 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4163 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1509 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4164 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4165 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1509 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4166 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 296688) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 296688) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 296688) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4190 :
    Nat :=
  Nat.add ec1702_3440_1_3832 ec1702_3440_1_3833

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4243 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n) ec1702_3440_1_96 ec1702_3440_1_800 :=
  fun (n : Real) ↦ ec1702_3440_1_3303 n ec1702_3440_1_96 (ec1702_3440_1_2137 n) ec1702_3440_1_800 (ec1702_3440_1_4016 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4262 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n) ec1702_3440_1_29 ec1702_3440_1_809 :=
  fun (n : Real) ↦ ec1702_3440_1_3141 n ec1702_3440_1_29 ec1702_3440_1_493 ec1702_3440_1_809 (ec1702_3440_1_4133 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4318 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) ec1702_3440_1_96 (ec1702_3440_1_812 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_3523 I ec_h0 n ec1702_3440_1_96 (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_812 I ec_h0) (ec1702_3440_1_4120 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4393 :
    Nat :=
  Nat.add ec1702_3440_1_3937 ec1702_3440_1_4190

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
@[reducible] noncomputable def ec23433_2402_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_765 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_257) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_257 (ec23433_2402_1_113 ℓ) (ec23433_2402_1_757 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_766 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_244) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_244 ec23433_2402_1_50 (ec23433_2402_1_762 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_767 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_251) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_251 ec23433_2402_1_50 (ec23433_2402_1_761 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_768 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_249) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_249 ec23433_2402_1_50 (ec23433_2402_1_760 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_769 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_262) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_262 ec23433_2402_1_44 (ec23433_2402_1_767 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_770 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_259) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_259 ec23433_2402_1_44 (ec23433_2402_1_766 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_771 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_261) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_261 ec23433_2402_1_44 (ec23433_2402_1_768 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_772 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_281) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_281 (ec23433_2402_1_125 I A C) (ec23433_2402_1_765 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_776 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_276) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_276 ec23433_2402_1_46 (ec23433_2402_1_770 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_777 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_280) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_280 ec23433_2402_1_46 (ec23433_2402_1_771 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_778 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_275) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_275 ec23433_2402_1_46 (ec23433_2402_1_769 I A C n r ℓ)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end


