-- Prove2me | Definitions.hex_02.hex_fb.Def_OAIQ844VE221
-- name    : OAIQ844VE221
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:44:34.659909+00:00
-- url     : https://prove2.me/theorems/02fbc0f0-4e67-59b2-8570-5eff1b96fe8f
-- title:
--   Definitions bundle OAIQ844VE221 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 424 declarations of OpenAI's Lean: 216 definitions and 208 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_6693`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1183`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1212`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1224` and 176 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE204`, `OAIQ844VE206` and `OAIQ844VE210` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE232`, `OAIQ844VE233`, `OAIQ844VE234` and `OAIQ844VE236`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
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
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_01.hex_de.Def_OAIQ844VE204
import Definitions.hex_40.hex_9d.Def_OAIQ844VE206
import Definitions.hex_77.hex_a1.Def_OAIQ844VE210

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec9403_3318_1_1539 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → ∀ (x : I → Int) (y : A → I → Int), (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short H (x i)) → (∀ (a : A) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short H (y a i)) → @Ne.{1} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C x) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (∀ (a : A), @Ne.{1} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.jac I A C ec_h0 ec_h1 x a) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (∀ (a : A) (i : I), @Eq.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C x) (y a i))) → ∀ (t : A → Int), And (∀ (i : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_961 I A ec_h2 C H) (t i)) (∀ (i : A), @Dvd.dvd.{0} Int Int.instDvd (ec9403_3318_1_165 A ec_h2 fun (j : A) ↦ ec9403_3318_1_140 (t j) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x j)) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x i)) → @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) fun (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (And (@Eq.{1} (I → Int) (ec9403_3318_1_1518 I A u) x) (@Eq.{1} (A → I → Int) (ec9403_3318_1_1519 I A u) y)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) (x : I → Int) (y : A → I → Int) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short H (x i)) (hy : ∀ (a : A) (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short H (y a i)) (hz : @Ne.{1} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C x) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (hj : ∀ (a : A), @Ne.{1} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.jac I A C ec_h0 ec_h1 x a) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (hval : ∀ (a : A) (i : I), @Eq.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C x) (y a i))) (t : A → Int) (h_1 : And (∀ (i : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_961 I A ec_h2 C H) (t i)) (∀ (i : A), @Dvd.dvd.{0} Int Int.instDvd (ec9403_3318_1_165 A ec_h2 fun (j : A) ↦ ec9403_3318_1_140 (t j) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x j)) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x i))) ↦ @And.casesOn.{0} (∀ (i : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_1522 I A ec_h2 C H) (t i)) (∀ (i : A), @Dvd.dvd.{0} Int Int.instDvd (ec9403_3318_1_165 A ec_h2 fun (j : A) ↦ ec9403_3318_1_140 (t j) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x j)) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x i)) (fun (x_1 : And (∀ (i : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_1522 I A ec_h2 C H) (t i)) (∀ (i : A), @Dvd.dvd.{0} Int Int.instDvd (ec9403_3318_1_165 A ec_h2 fun (j : A) ↦ ec9403_3318_1_140 (t j) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x j)) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x i))) ↦ @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) fun (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (And (@Eq.{1} (I → Int) (ec9403_3318_1_1518 I A u) x) (@Eq.{1} (A → I → Int) (ec9403_3318_1_1519 I A u) y))) h_1 fun (st : ∀ (i : A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_1522 I A ec_h2 C H) (t i)) (hd : ∀ (i : A), @Dvd.dvd.{0} Int Int.instDvd (ec9403_3318_1_165 A ec_h2 fun (j : A) ↦ ec9403_3318_1_140 (t j) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x j)) (ec9403_3318_1_143 I A ec_h0 ec_h1 C x i)) ↦ @And.casesOn.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_164 (ec9403_3318_1_473 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) H) (ec9403_3318_1_1532 I A C x y t)) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_164 (ec9403_3318_1_473 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) H) (ec9403_3318_1_149 I A ec_h0 ec_h1 ec_h2 C (ec9403_3318_1_1528 I A x y t) i)) (fun (x_1 : And (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_164 (ec9403_3318_1_473 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) H) (ec9403_3318_1_1532 I A C x y t)) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_164 (ec9403_3318_1_473 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) H) (ec9403_3318_1_149 I A ec_h0 ec_h1 ec_h2 C (ec9403_3318_1_1528 I A x y t) i))) ↦ @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) fun (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (And (@Eq.{1} (I → Int) (ec9403_3318_1_1518 I A u) x) (@Eq.{1} (A → I → Int) (ec9403_3318_1_1519 I A u) y))) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.short_label H n I ec_h0 A ec_h2 C h ec_h1 (ec9403_3318_1_1528 I A x y t) (ec9403_3318_1_1302 I A ec_h0 ec_h2 C n H h x hx) ((by (try delta OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w); exact (ec9403_3318_1_1313 I A ec_h0 ec_h2 C n H h))) (ec9403_3318_1_1303 I A ec_h0 ec_h2 C n H h y hy) fun (a : A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec9403_3318_1_1522 I A ec_h2 C H) (ec9403_3318_1_1527 I A C H) (t a) (st a) (ec9403_3318_1_1517 I A ec_h0 ec_h2 C n H h)) fun (sz : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_164 (ec9403_3318_1_473 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) H) (ec9403_3318_1_1532 I A C x y t)) (size : ∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec9403_3318_1_164 (ec9403_3318_1_473 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) H) (ec9403_3318_1_149 I A ec_h0 ec_h1 ec_h2 C (ec9403_3318_1_1528 I A x y t) i)) ↦ @Exists.intro.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (fun (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ And (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H u) (And (@Eq.{1} (I → Int) (ec9403_3318_1_1518 I A u) x) (@Eq.{1} (A → I → Int) (ec9403_3318_1_1519 I A u) y))) (ec9403_3318_1_1536 I A x y t) (@And.intro (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target I A ec_h0 ec_h1 ec_h2 C H (ec9403_3318_1_1536 I A x y t)) (And (@Eq.{1} (I → Int) (ec9403_3318_1_1533 I A x y t) x) (@Eq.{1} (A → I → Int) (ec9403_3318_1_1535 I A x y t) y)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Target.mk I A ec_h0 ec_h1 ec_h2 C H (ec9403_3318_1_1536 I A x y t) (@And.intro (@Ne.{1} Int (ec9403_3318_1_1537 I A C x y t) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (∀ (a : A) (i : I), @Eq.{1} Int (ec9403_3318_1_140 (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec9403_3318_1_452 I) ec9403_3318_1_79) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec9403_3318_1_452 I) ec9403_3318_1_79) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (ec9403_3318_1_1533 I A x y t)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) (ec9403_3318_1_1534 I A x y t)) (ec9403_3318_1_140 (ec9403_3318_1_1537 I A C x y t) (ec9403_3318_1_1535 I A x y t a i))) hz fun (a : A) (i : I) ↦ @Eq.trans.{1} Int (ec9403_3318_1_76 (@instHMul.{0} Int (@MulOne.toMul.{0} Int ec9403_3318_1_157)) (ec9403_3318_1_1538 I A C x y t a i) (ec9403_3318_1_45 (@One.toOfNat1.{0} Int (@MulOne.toOne.{0} Int ec9403_3318_1_157)))) (ec9403_3318_1_1538 I A C x y t a i) (ec9403_3318_1_140 (ec9403_3318_1_1537 I A C x y t) (ec9403_3318_1_1535 I A x y t a i)) (@mul_one.{0} Int ec9403_3318_1_110 (ec9403_3318_1_1538 I A C x y t a i)) (hval a i)) (@rfl.{1} Int (ec9403_3318_1_1534 I A x y t)) hx hy sz size hj hd) (@And.intro (@Eq.{1} (I → Int) (ec9403_3318_1_1533 I A x y t) x) (@Eq.{1} (A → I → Int) (ec9403_3318_1_1535 I A x y t) y) (@rfl.{1} (I → Int) (ec9403_3318_1_1533 I A x y t)) (@rfl.{1} (A → I → Int) (ec9403_3318_1_1535 I A x y t))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma exists_target (h : C.Bounds n H)
    (x : I → ℤ) (y : A → I → ℤ)
    (hx : ∀ i, Short H (x i)) (hy : ∀ a i, Short H (y a i))
    (hz : C.z x ≠ 0) (hj : ∀ a, C.jac x a ≠ 0)
    (hval : ∀ a i, eval x (C.N a i) = C.z x * y a i) :
    ∃ u, C.Target H u ∧ u.x = x ∧ u.y = y := by
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (ec9403_3318_1_1427 I A ec_h0 ec_h1 ec_h2 C n H h x y hx hj (ec9403_3318_1_1539 I A ec_h0 ec_h1 ec_h2 C n H h x y hx hy hz hj hval)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec1702_3440_1_4170 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4171 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4172 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4173 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4174 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4175 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4176 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4179 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4162 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4244 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2137 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 ec1702_3440_1_96) :=
  fun (n : Real) ↦ ec1702_3440_1_3309 n ec1702_3440_1_96 (ec1702_3440_1_2137 n) ec1702_3440_1_800 (ec1702_3440_1_4016 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4304 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4300 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4305 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4300 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4306 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4300 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4333 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3234 n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 (nat_lit 1)) :=
  fun (n : Real) ↦ ec1702_3440_1_3311 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4243 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4341 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10476) ec1702_3440_1_551 (ec1702_3440_1_3011 n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_551 (nat_lit 1)) :=
  fun (n : Real) ↦ ec1702_3440_1_3139 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10476)) (ec1702_3440_1_4262 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4524 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1442 (ec1702_3440_1_4097 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_1442 ec1702_3440_1_1332 (ec1702_3440_1_4097 I A C n) (ec1702_3440_1_4164 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4547 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4548 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4552 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4625 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3300 n) (Nat.add ec1702_3440_1_1377 ec1702_3440_1_816) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3300 n) (ec1702_3440_1_1995 n) (ec1702_3440_1_2137 n) ec1702_3440_1_1377 ec1702_3440_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3300 n) ec1702_3440_1_306 (ec1702_3440_1_1771 n) ec1702_3440_1_546 ec1702_3440_1_989 (ec1702_3440_1_3309 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4243 n)) (ec1702_3440_1_3309 n ec1702_3440_1_214 (ec1702_3440_1_1771 n) (ec1702_3440_1_2650 n) (ec1702_3440_1_3298 n))) (ec1702_3440_1_3311 n ec1702_3440_1_96 (ec1702_3440_1_2137 n) ec1702_3440_1_800 (ec1702_3440_1_4016 n)) (ec1702_3440_1_1968 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4636 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4637 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4641 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4642 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4646 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1368 (ec1702_3440_1_4044 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_1368 ec1702_3440_1_167 (ec1702_3440_1_4044 I A C n) (ec1702_3440_1_4524 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4672 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1346 (ec1702_3440_1_3916 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_1346 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_3916 I A C n) (ec1702_3440_1_4646 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4688 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1509 ec1702_3440_1_1274) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4163 I A C n ec1702_3440_1_1274 (ec1702_3440_1_60 n) (ec1702_3440_1_3870 I A C n) (ec1702_3440_1_4672 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4689 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1274 (ec1702_3440_1_3870 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_1274 (ec1702_3440_1_60 n) (ec1702_3440_1_3870 I A C n) (ec1702_3440_1_4672 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4699 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1203 (ec1702_3440_1_3764 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_1203 (ec1702_3440_1_1287 n) (ec1702_3440_1_3764 I A C n) (ec1702_3440_1_4689 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4709 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_1046 (ec1702_3440_1_3620 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_1046 (ec1702_3440_1_1373 n) (ec1702_3440_1_3620 I A C) (ec1702_3440_1_4699 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4719 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1509 ec1702_3440_1_934) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4165 I A C n ec1702_3440_1_934 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3509 I A C) (ec1702_3440_1_4709 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4720 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_934 (ec1702_3440_1_3509 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_934 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3509 I A C) (ec1702_3440_1_4709 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4727 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_752 (ec1702_3440_1_3175 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_752 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3175 I A C) (ec1702_3440_1_4720 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4733 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_633 ec1702_3440_1_2610 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_633 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2610 (ec1702_3440_1_4727 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4740 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1509 ec1702_3440_1_335) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4165 I A C n ec1702_3440_1_335 ec1702_3440_1_1342 ec1702_3440_1_1702 (ec1702_3440_1_4733 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4741 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1509 ec1702_3440_1_335) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4163 I A C n ec1702_3440_1_335 ec1702_3440_1_1342 ec1702_3440_1_1702 (ec1702_3440_1_4733 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4742 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_335 ec1702_3440_1_1702 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_335 ec1702_3440_1_1342 ec1702_3440_1_1702 (ec1702_3440_1_4733 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4748 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_260 ec1702_3440_1_1286 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_260 ec1702_3440_1_182 ec1702_3440_1_1286 (ec1702_3440_1_4742 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4754 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) ec1702_3440_1_145 ec1702_3440_1_679 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4166 I A C n ec1702_3440_1_145 ec1702_3440_1_165 ec1702_3440_1_679 (ec1702_3440_1_4748 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4780 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1695 ec1702_3440_1_2366) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4176 I A C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_1695 ec1702_3440_1_2366 (ec1702_3440_1_4163 I A C n ec1702_3440_1_145 ec1702_3440_1_165 ec1702_3440_1_679 (ec1702_3440_1_4748 I A C n)) (ec1702_3440_1_4165 I A C n ec1702_3440_1_1442 ec1702_3440_1_1332 (ec1702_3440_1_4097 I A C n) (ec1702_3440_1_4164 I A C n)) ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4806 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3687 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3166 ec1702_3440_1_3687) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3166 ec1702_3440_1_3687 Bool.false Bool.false (ec1702_3440_1_4174 I A C n ec1702_3440_1_3136 Bool.false (nat_lit 255) (ec1702_3440_1_4176 I A C n (ec1702_3440_1_225 n) (ec1702_3440_1_1287 n) ec1702_3440_1_2258 ec1702_3440_1_2095 (ec1702_3440_1_4170 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_2147 (nat_lit 6) (ec1702_3440_1_4688 I A C n)) (ec1702_3440_1_4165 I A C n ec1702_3440_1_1203 (ec1702_3440_1_1287 n) (ec1702_3440_1_3764 I A C n) (ec1702_3440_1_4689 I A C n)) (ec1702_3440_1_898 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4810 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3068) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_3068 Bool.false (nat_lit 255) (ec1702_3440_1_4179 I A C n (ec1702_3440_1_1373 n) (ec1702_3440_1_1309 n) ec1702_3440_1_2041 ec1702_3440_1_2114 (ec1702_3440_1_4163 I A C n ec1702_3440_1_1046 (ec1702_3440_1_1373 n) (ec1702_3440_1_3620 I A C) (ec1702_3440_1_4699 I A C n)) (ec1702_3440_1_4163 I A C n ec1702_3440_1_1203 (ec1702_3440_1_1287 n) (ec1702_3440_1_3764 I A C n) (ec1702_3440_1_4689 I A C n)) (ec1702_3440_1_1302 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4812 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 5887)) ec1702_3440_1_3041) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_3041 Bool.false (nat_lit 5887) (ec1702_3440_1_4176 I A C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_1809 ec1702_3440_1_2310 (ec1702_3440_1_4741 I A C n) (ec1702_3440_1_4165 I A C n ec1702_3440_1_1368 ec1702_3440_1_167 (ec1702_3440_1_4044 I A C n) (ec1702_3440_1_4524 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4827 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_2777 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1766 ec1702_3440_1_2777) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_1766 ec1702_3440_1_2777 Bool.true Bool.false (ec1702_3440_1_4174 I A C n ec1702_3440_1_1659 Bool.true (nat_lit 18781) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4162 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4162 I A C n)) (ec1702_3440_1_4165 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 296688)) (ec1702_3440_1_4754 I A C n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4828 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 5887)) ec1702_3440_1_3015) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_3015 Bool.false (nat_lit 5887) (ec1702_3440_1_4780 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4848 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_2339 ec1702_3440_1_1726) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4162 I A C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_2339 ec1702_3440_1_1726 (ec1702_3440_1_4170 I A C n ec1702_3440_1_167 ec1702_3440_1_2303 (nat_lit 1) (ec1702_3440_1_4163 I A C n ec1702_3440_1_1368 ec1702_3440_1_167 (ec1702_3440_1_4044 I A C n) (ec1702_3440_1_4524 I A C n))) (ec1702_3440_1_4163 I A C n ec1702_3440_1_260 ec1702_3440_1_182 ec1702_3440_1_1286 (ec1702_3440_1_4742 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4850 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2147 ec1702_3440_1_1977) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4175 I A C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2147 ec1702_3440_1_1977 (ec1702_3440_1_4688 I A C n) (ec1702_3440_1_4719 I A C n) (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4856 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3073 ec1702_3440_1_3054) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3073 ec1702_3440_1_3054 Bool.false Bool.false (ec1702_3440_1_4812 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4871 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2369 I A C n) ec1702_3440_1_1381) (Nat.add ec1702_3440_1_2264 ec1702_3440_1_1855) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4173 I A C n (ec1702_3440_1_2369 I A C n) ec1702_3440_1_1381 ec1702_3440_1_2264 ec1702_3440_1_1855 (ec1702_3440_1_4165 I A C n ec1702_3440_1_1346 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_3916 I A C n) (ec1702_3440_1_4646 I A C n)) (ec1702_3440_1_4171 I A C n ec1702_3440_1_1342 ec1702_3440_1_1817 (nat_lit 3) (ec1702_3440_1_4740 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4881 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) ec1702_3440_1_165 ec1702_3440_1_1689 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3042 ec1702_3440_1_1689) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4176 I A C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_3042 ec1702_3440_1_1689 (ec1702_3440_1_4848 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4882 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 4351)) ec1702_3440_1_3066) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_3066 Bool.false (nat_lit 4351) (ec1702_3440_1_4850 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4928 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3497 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3089 ec1702_3440_1_3497) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3089 ec1702_3440_1_3497 Bool.false Bool.false (ec1702_3440_1_4882 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4931 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4162 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_1373 n)) (Nat.add ec1702_3440_1_1865 ec1702_3440_1_2042) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4173 I A C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_1373 n) ec1702_3440_1_1865 ec1702_3440_1_2042 (ec1702_3440_1_4165 I A C n ec1702_3440_1_633 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2610 (ec1702_3440_1_4727 I A C n)) (ec1702_3440_1_4165 I A C n ec1702_3440_1_1046 (ec1702_3440_1_1373 n) (ec1702_3440_1_3620 I A C) (ec1702_3440_1_4699 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4956 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1495 I A C) (ec1702_3440_1_853 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2057 ec1702_3440_1_1925) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4176 I A C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2057 ec1702_3440_1_1925 (ec1702_3440_1_4170 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1972 (nat_lit 20) (ec1702_3440_1_4163 I A C n ec1702_3440_1_934 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3509 I A C) (ec1702_3440_1_4709 I A C n))) (ec1702_3440_1_4165 I A C n ec1702_3440_1_752 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3175 I A C) (ec1702_3440_1_4720 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4960 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2057 ec1702_3440_1_1925) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4956 I A C n (ec1702_3440_1_1244 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4976 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1495 I A C)) (ec1702_3440_1_1571 ec1702_3440_1_752) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 296688) ec1702_3440_1_1509 (Nat.add (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1571 ec1702_3440_1_752) (Nat.add ec1702_3440_1_2264 ec1702_3440_1_1855))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1495 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1495 I A C) (Nat.add ec1702_3440_1_2264 ec1702_3440_1_1855) (ec1702_3440_1_1571 ec1702_3440_1_752) (ec1702_3440_1_4871 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4990 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1885 ec1702_3440_1_2047) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4179 I A C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_694 I A C) ec1702_3440_1_1885 ec1702_3440_1_2047 (ec1702_3440_1_4163 I A C n ec1702_3440_1_633 (ec1702_3440_1_1494 I A C) ec1702_3440_1_2610 (ec1702_3440_1_4727 I A C n)) (ec1702_3440_1_4171 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1977 (nat_lit 3) (ec1702_3440_1_4719 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4991 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_2987) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_2987 Bool.false (nat_lit 255) (ec1702_3440_1_4960 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4993 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1885 ec1702_3440_1_2047) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4990 I A C n (ec1702_3440_1_1245 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5021 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_2963) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_2963 Bool.false (nat_lit 255) (ec1702_3440_1_4993 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5030 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3683 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3033 ec1702_3440_1_3683) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3033 ec1702_3440_1_3683 Bool.false Bool.false (ec1702_3440_1_4991 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5052 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3005 ec1702_3440_1_3087) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3005 ec1702_3440_1_3087 Bool.false Bool.false (ec1702_3440_1_5021 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5112 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_2276 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2256 ec1702_3440_1_2960) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4179 I A C n (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_2276 I A C n) ec1702_3440_1_2256 ec1702_3440_1_2960 (ec1702_3440_1_4163 I A C n ec1702_3440_1_1346 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_3916 I A C n) (ec1702_3440_1_4646 I A C n)) (ec1702_3440_1_4931 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5158 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1595 ec1702_3440_1_1817) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4176 I A C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1595 ec1702_3440_1_1817 (ec1702_3440_1_4163 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 296688)) (ec1702_3440_1_4754 I A C n)) (ec1702_3440_1_4740 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5160 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1595 ec1702_3440_1_1817) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5158 I A C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5164 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1844 ec1702_3440_1_1814) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4175 I A C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1844 ec1702_3440_1_1814 (ec1702_3440_1_4170 I A C n ec1702_3440_1_1342 ec1702_3440_1_1809 (nat_lit 594) (ec1702_3440_1_4741 I A C n)) (ec1702_3440_1_4171 I A C n ec1702_3440_1_182 ec1702_3440_1_1764 (nat_lit 256) (ec1702_3440_1_4165 I A C n ec1702_3440_1_260 ec1702_3440_1_182 ec1702_3440_1_1286 (ec1702_3440_1_4742 I A C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5165 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1844 ec1702_3440_1_1814) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5164 I A C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5178 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 18781)) ec1702_3440_1_2712) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_2712 Bool.false (nat_lit 18781) (ec1702_3440_1_5160 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5183 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 22)) ec1702_3440_1_2872) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_2872 Bool.false (nat_lit 22) (ec1702_3440_1_5165 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5218 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3235 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2920 ec1702_3440_1_3235) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_2920 ec1702_3440_1_3235 Bool.false Bool.true (ec1702_3440_1_5183 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5283 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 296688) ec1702_3440_1_1509 (Nat.add (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1571 ec1702_3440_1_752) (Nat.add ec1702_3440_1_2264 ec1702_3440_1_1855))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1495 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4976 I A C n (ec1702_3440_1_4163 I A C n ec1702_3440_1_752 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3175 I A C) (ec1702_3440_1_4720 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5284 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 296688) ec1702_3440_1_1509 (Nat.add (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add (ec1702_3440_1_1571 ec1702_3440_1_752) (Nat.add ec1702_3440_1_2264 ec1702_3440_1_1855))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1495 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5283 I A C n (nat_lit 255)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5286 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 296688) ec1702_3440_1_1509 (ec1702_3440_1_4137 I A C n)) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1495 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5284 I A C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5303 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3042 ec1702_3440_1_1689) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4881 I A C n (ec1702_3440_1_4165 I A C n ec1702_3440_1_145 ec1702_3440_1_165 ec1702_3440_1_679 (ec1702_3440_1_4748 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5305 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3042 ec1702_3440_1_1689) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5303 I A C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5335 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.mul (Nat.succ (nat_lit 5887)) ec1702_3440_1_3361) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4174 I A C n ec1702_3440_1_3361 Bool.false (nat_lit 5887) (ec1702_3440_1_5305 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5357 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3390 ec1702_3440_1_3245) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3390 ec1702_3440_1_3245 Bool.false Bool.false (ec1702_3440_1_5335 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5374 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3073 ec1702_3440_1_3054) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4856 I A C n (ec1702_3440_1_4828 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5483 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3005 ec1702_3440_1_3087) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5052 I A C n (ec1702_3440_1_4810 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5556 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_1766 ec1702_3440_1_2777) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4827 I A C n (ec1702_3440_1_5178 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5570 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3390 ec1702_3440_1_3245) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5357 I A C n (ec1702_3440_1_4174 I A C n ec1702_3440_1_3210 Bool.false (nat_lit 5887) (ec1702_3440_1_4175 I A C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2361 ec1702_3440_1_2157 (ec1702_3440_1_4163 I A C n ec1702_3440_1_1442 ec1702_3440_1_1332 (ec1702_3440_1_4097 I A C n) (ec1702_3440_1_4164 I A C n)) (ec1702_3440_1_4165 I A C n ec1702_3440_1_1274 (ec1702_3440_1_60 n) (ec1702_3440_1_3870 I A C n) (ec1702_3440_1_4672 I A C n)) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5601 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3833 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3832 ec1702_3440_1_3833) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3832 ec1702_3440_1_3833 Bool.false Bool.false (ec1702_3440_1_5570 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5675 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3166 ec1702_3440_1_3687) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4806 I A C n (ec1702_3440_1_5374 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5703 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_4190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3937 ec1702_3440_1_4190) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3937 ec1702_3440_1_4190 Bool.false Bool.false (ec1702_3440_1_5675 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5819 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3033 ec1702_3440_1_3683) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5030 I A C n (ec1702_3440_1_5483 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5951 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_2920 ec1702_3440_1_3235) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5218 I A C n (ec1702_3440_1_5556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5966 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_3915 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3689 ec1702_3440_1_3915) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_3689 ec1702_3440_1_3915 Bool.true Bool.false (ec1702_3440_1_5951 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6281 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_3689 ec1702_3440_1_3915) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5966 I A C n (ec1702_3440_1_5819 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6287 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) ec1702_3440_1_4393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4162 I A C n) (Nat.add ec1702_3440_1_4160 ec1702_3440_1_4393) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4172 I A C n ec1702_3440_1_4160 ec1702_3440_1_4393 Bool.true Bool.false (ec1702_3440_1_6281 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6603 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3987 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6604 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3988 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6608 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_584 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3981 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6612 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3992 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6619 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4305 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6620 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16692) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16692) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16692) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_584 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3982 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6629 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3986 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6639 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_3984 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3991 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6640 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4637 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6644 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3984 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3989 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6661 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4306 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6663 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4304 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6693 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (x : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec1702_3440_1_494 I A ec_h0 ec_h1 ec_h2 C u x

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec23433_2402_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_291

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_308 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_300

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_310 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_300

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_317 :
    Nat :=
  ec23433_2402_1_310 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_331 :
    Nat :=
  ec23433_2402_1_308 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_342 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_345 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_317

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_346 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_16

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_353 :
    Nat :=
  Nat.mul (nat_lit 69) ec23433_2402_1_331

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_360 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_67

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_361 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_67

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20492)) ec23433_2402_1_345

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_371 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_98

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_383 :
    Nat :=
  Nat.mul (nat_lit 594) ec23433_2402_1_360

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_385 :
    Nat :=
  Nat.mul (nat_lit 1) ec23433_2402_1_361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_388 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_98

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_389 :
    Nat :=
  Nat.mul (nat_lit 100) ec23433_2402_1_361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_395 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_146

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_397 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_146

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_406 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_157

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_412 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_157

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_416 :
    Nat :=
  Nat.mul (nat_lit 1) ec23433_2402_1_397

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_430 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_431 :
    Nat :=
  Nat.mul (nat_lit 256) ec23433_2402_1_406

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_435 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_451 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_453 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_466 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_469 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_490 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_233

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_495 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_233

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_499 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_501 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_250

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_507 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_514 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_257

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_519 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_520 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_522 :
    Nat :=
  ec23433_2402_1_310 ec23433_2402_1_291

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_523 :
    Nat :=
  Nat.mul (nat_lit 2) ec23433_2402_1_519

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_524 :
    Nat :=
  ec23433_2402_1_308 ec23433_2402_1_291

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_550 :
    Nat :=
  Nat.add ec23433_2402_1_353 ec23433_2402_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_555 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 296)) ec23433_2402_1_550

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_556 :
    Nat :=
  Nat.add ec23433_2402_1_360 ec23433_2402_1_395

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_565 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_556

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_571 :
    Nat :=
  Nat.add ec23433_2402_1_383 ec23433_2402_1_431

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_580 :
    Nat :=
  Nat.add ec23433_2402_1_416 ec23433_2402_1_412

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_583 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec23433_2402_1_571

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_592 :
    Nat :=
  Nat.add ec23433_2402_1_342 ec23433_2402_1_520

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_601 :
    Nat :=
  Nat.add ec23433_2402_1_524 ec23433_2402_1_346

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_606 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_592

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_612 :
    Nat :=
  Nat.add ec23433_2402_1_453 ec23433_2402_1_469

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_614 :
    Nat :=
  Nat.add ec23433_2402_1_430 ec23433_2402_1_495

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_615 :
    Nat :=
  Nat.add ec23433_2402_1_520 ec23433_2402_1_385

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_618 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_601

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_620 :
    Nat :=
  Nat.add ec23433_2402_1_388 ec23433_2402_1_522

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_625 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_614

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_631 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_620

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_635 :
    Nat :=
  Nat.add ec23433_2402_1_507 ec23433_2402_1_466

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_636 :
    Nat :=
  Nat.add ec23433_2402_1_523 ec23433_2402_1_451

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_637 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_635

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_638 :
    Nat :=
  Nat.add ec23433_2402_1_499 ec23433_2402_1_514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_639 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_636

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_647 :
    Nat :=
  Nat.add ec23433_2402_1_370 ec23433_2402_1_555

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_655 :
    Nat :=
  Nat.add ec23433_2402_1_580 ec23433_2402_1_371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_662 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_655

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_670 :
    Nat :=
  Nat.add ec23433_2402_1_612 ec23433_2402_1_435

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_671 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_673 :
    Nat :=
  Nat.add ec23433_2402_1_501 ec23433_2402_1_615

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_674 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_673

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_682 :
    Nat :=
  Nat.add ec23433_2402_1_490 ec23433_2402_1_638

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_686 :
    Nat :=
  ec23433_2402_1_9 ec23433_2402_1_682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_704 :
    Nat :=
  Nat.add ec23433_2402_1_618 ec23433_2402_1_606

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_716 :
    Nat :=
  Nat.add ec23433_2402_1_662 ec23433_2402_1_565

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_717 :
    Nat :=
  Nat.add ec23433_2402_1_639 ec23433_2402_1_631

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_720 :
    Nat :=
  Nat.add ec23433_2402_1_637 ec23433_2402_1_647

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_732 :
    Nat :=
  Nat.add ec23433_2402_1_686 ec23433_2402_1_625

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_744 :
    Nat :=
  Nat.add ec23433_2402_1_583 ec23433_2402_1_704

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_751 :
    Nat :=
  Nat.add ec23433_2402_1_671 ec23433_2402_1_674

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_774 :
    Nat :=
  Nat.add ec23433_2402_1_717 ec23433_2402_1_716

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_779 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_291) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_291 ec23433_2402_1_245 (ec23433_2402_1_772 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_784 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec23433_2402_1_288 (ec23433_2402_1_777 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_789 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68304) ec23433_2402_1_290 (ec23433_2402_1_776 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_790 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16528) ec23433_2402_1_289 (ec23433_2402_1_778 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_824 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_602 I A C ℓ (ec23433_2402_1_321 I A C ℓ (@Semigroup.toMul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_680 I A C ℓ))) (ec23433_2402_1_692 I A C u ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_825 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_826 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_300 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_827 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_828 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_300 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_829 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_830 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_831 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k : Nat) («s» : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ n_1) k) «s» :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_832 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_833 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_834 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_835 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_836 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_837 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_838 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23433_2402_1_827 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_839 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_758 I A C ℓ (ec23433_2402_1_692 I A C u ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_840 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_248 ec23433_2402_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec23433_2402_1_248) (Nat.mul n_1 ec23433_2402_1_361) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_836 I A C n r ℓ ec23433_2402_1_248 ec23433_2402_1_361

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_841 :
    Nat :=
  Nat.add ec23433_2402_1_732 ec23433_2402_1_751

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_842 :
    Nat :=
  Nat.add ec23433_2402_1_720 ec23433_2402_1_774

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_844 :
    ∀ (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_456 r ℓ) (Nat.add ec23433_2402_1_252 ec23433_2402_1_196) Bool.false :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23433_2402_1_456 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_87 ℓ) r) (ec23433_2402_1_192 r ℓ) ec23433_2402_1_252 ec23433_2402_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23433_2402_1_456 r ℓ) (ec23433_2402_1_87 ℓ) r ec23433_2402_1_173 ec23433_2402_1_144 (ec23433_2402_1_462 r ℓ ec23433_2402_1_27 (ec23433_2402_1_87 ℓ) (ec23433_2402_1_84 r) (ec23433_2402_1_666 r ℓ)) (ec23433_2402_1_462 r ℓ (nat_lit 1) r (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23433_2402_1_706 r ℓ))) (ec23433_2402_1_455 r ℓ ec23433_2402_1_59 (ec23433_2402_1_192 r ℓ) (ec23433_2402_1_217 r ℓ) (ec23433_2402_1_461 r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec23433_2402_1_74 ℓ) r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_848 :
    Nat :=
  Nat.add ec23433_2402_1_744 ec23433_2402_1_841

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_849 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_236 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368 (Nat.add ec23433_2402_1_185 ec23433_2402_1_237) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_236 (nat_lit 0) (ec23433_2402_1_81 ec23433_2402_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec23433_2402_1_426) (ec23433_2402_1_420 ec23433_2402_1_26 ec23433_2402_1_236 ec23433_2402_1_165 ec23433_2402_1_425) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec23433_2402_1_426 ec23433_2402_1_185 ec23433_2402_1_237 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec23433_2402_1_426 ec23433_2402_1_129 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23433_2402_1_426 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec23433_2402_1_426) (ec23433_2402_1_423 (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec23433_2402_1_651) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec23433_2402_1_426 ec23433_2402_1_120 ec23433_2402_1_236 ec23433_2402_1_150 ec23433_2402_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23433_2402_1_426 ec23433_2402_1_83 ec23433_2402_1_108 (nat_lit 10) (ec23433_2402_1_420 (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec23433_2402_1_651)) (ec23433_2402_1_423 ec23433_2402_1_26 ec23433_2402_1_236 ec23433_2402_1_165 ec23433_2402_1_425) ec23433_2402_1_312))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_850 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_236 n ec23433_2402_1_849 (ec23433_2402_1_137 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_852 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_97 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec23433_2402_1_97 I A C) (ec23433_2402_1_850 I A ec_h0 ec_h2 C n r h) (ec23433_2402_1_128 I A ec_h0 ec_h2 C n r h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_861 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_291 (ec23433_2402_1_772 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_291 ec23433_2402_1_245 (ec23433_2402_1_772 I A C n r ℓ) (ec23433_2402_1_829 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_866 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_192 r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_143 (ec23433_2402_1_377 r ℓ) (ec23433_2402_1_202 ec23433_2402_1_465) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_192 r ℓ) (nat_lit 0) ec23433_2402_1_200 (ec23433_2402_1_467 r ℓ) (ec23433_2402_1_667 r ℓ) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec23433_2402_1_464 r ℓ ec23433_2402_1_198 ec23433_2402_1_465 Bool.false Bool.true (ec23433_2402_1_481 r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_87 ℓ) (nat_lit 0) ec23433_2402_1_172 (ec23433_2402_1_477 r ℓ) (ec23433_2402_1_707 r ℓ) (ec23433_2402_1_575 ℓ hp)) (ec23433_2402_1_464 r ℓ ec23433_2402_1_158 ec23433_2402_1_359 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_456 r ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r (nat_lit 0) ec23433_2402_1_148 (ec23433_2402_1_477 r ℓ) (ec23433_2402_1_728 r ℓ) (ec23433_2402_1_112 r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec23433_2402_1_138 I A ec_h0 ec_h2 C n r h))) (ec23433_2402_1_844 r ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_870 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)) (ec23433_2402_1_125 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_300 ec23433_2402_1_281) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_281 (ec23433_2402_1_125 I A C) (ec23433_2402_1_765 I A C n r ℓ) (ec23433_2402_1_861 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_871 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_281 (ec23433_2402_1_765 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_281 (ec23433_2402_1_125 I A C) (ec23433_2402_1_765 I A C n r ℓ) (ec23433_2402_1_861 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_875 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_257 (ec23433_2402_1_757 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_257 (ec23433_2402_1_113 ℓ) (ec23433_2402_1_757 I A C n r ℓ) (ec23433_2402_1_871 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_876 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ (ec23433_2402_1_398 I A C r ℓ).1 ((ec23433_2402_1_229 I A C).1 (ec23433_2402_1_852 I A ec_h0 ec_h2 C n r h)) (ec23433_2402_1_866 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_880 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_250 (ec23433_2402_1_750 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_250 (ec23433_2402_1_246 I A C) (ec23433_2402_1_750 I A C n r ℓ) (ec23433_2402_1_875 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_884 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_233 (ec23433_2402_1_723 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_233 (ec23433_2402_1_343 I A C ℓ) (ec23433_2402_1_723 I A C n r ℓ) (ec23433_2402_1_880 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_889 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_223 (ec23433_2402_1_712 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_223 (ec23433_2402_1_213 r ℓ) (ec23433_2402_1_712 I A C n r ℓ) (ec23433_2402_1_884 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_893 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_211 (ec23433_2402_1_679 I A C n r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_211 (ec23433_2402_1_283 I A C) (ec23433_2402_1_679 I A C n r ℓ) (ec23433_2402_1_889 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_897 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_194 (ec23433_2402_1_607 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_194 (ec23433_2402_1_463 I A C r ℓ) (ec23433_2402_1_607 n) (ec23433_2402_1_893 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_901 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_157 (ec23433_2402_1_557 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_157 ec23433_2402_1_49 (ec23433_2402_1_557 n) (ec23433_2402_1_897 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_905 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_146 (ec23433_2402_1_536 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_146 ec23433_2402_1_56 (ec23433_2402_1_536 n) (ec23433_2402_1_901 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_909 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_98 (ec23433_2402_1_480 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_98 ec23433_2402_1_54 (ec23433_2402_1_480 n) (ec23433_2402_1_905 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_917 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23433_2402_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_300 ec23433_2402_1_67) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_67 ec23433_2402_1_248 (ec23433_2402_1_239 n) (ec23433_2402_1_909 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_918 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ)) ec23433_2402_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_300 ec23433_2402_1_67) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_67 ec23433_2402_1_248 (ec23433_2402_1_239 n) (ec23433_2402_1_909 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_919 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_67 (ec23433_2402_1_239 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_67 ec23433_2402_1_248 (ec23433_2402_1_239 n) (ec23433_2402_1_909 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_922 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) ec23433_2402_1_16 ec23433_2402_1_181 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_825 I A C n r ℓ ec23433_2402_1_16 (ec23433_2402_1_20 n) ec23433_2402_1_181 (ec23433_2402_1_919 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_923 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_636) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_636 Bool.false (nat_lit 12799) (ec23433_2402_1_832 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23433_2402_1_125 I A C)) (ec23433_2402_1_283 I A C) ec23433_2402_1_523 ec23433_2402_1_451 (ec23433_2402_1_837 I A C n r ℓ (ec23433_2402_1_125 I A C) ec23433_2402_1_519 (nat_lit 2) (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_281 (ec23433_2402_1_125 I A C) (ec23433_2402_1_765 I A C n r ℓ) (ec23433_2402_1_861 I A C n r ℓ))) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_211 (ec23433_2402_1_283 I A C) (ec23433_2402_1_679 I A C n r ℓ) (ec23433_2402_1_889 I A C n r ℓ)) (ec23433_2402_1_229 I A C).2.1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_933 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_245 ec23433_2402_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_388 ec23433_2402_1_522) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_832 I A C n r ℓ ec23433_2402_1_54 ec23433_2402_1_245 ec23433_2402_1_388 ec23433_2402_1_522 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_98 ec23433_2402_1_54 (ec23433_2402_1_480 n) (ec23433_2402_1_905 I A C n r ℓ)) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_291 ec23433_2402_1_245 (ec23433_2402_1_772 I A C n r ℓ) (ec23433_2402_1_829 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_934 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec23433_2402_1_83)) (Nat.mul (nat_lit 69) ec23433_2402_1_331) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_837 I A C n r ℓ ec23433_2402_1_83 ec23433_2402_1_331 (nat_lit 69) (ec23433_2402_1_826 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 917572)) (ec23433_2402_1_922 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_935 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_388 ec23433_2402_1_522) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_933 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec23433_2402_1_236 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_941 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_631 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_639 ec23433_2402_1_631) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_639 ec23433_2402_1_631 Bool.false Bool.false (ec23433_2402_1_923 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_943 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_317) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_830 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_827 I A C n r ℓ)) (ec23433_2402_1_828 I A C n r ℓ (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 917572)) (ec23433_2402_1_922 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_944 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add (nat_lit 0) ec23433_2402_1_317) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_943 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_946 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_620) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_620 Bool.false (nat_lit 12799) (ec23433_2402_1_935 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_947 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23433_2402_1_248) ec23433_2402_1_389 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec23433_2402_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23433_2402_1_248) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_353 ec23433_2402_1_389) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_830 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec23433_2402_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23433_2402_1_248) ec23433_2402_1_353 ec23433_2402_1_389 (ec23433_2402_1_934 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_952 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE ec23433_2402_1_245 (ec23433_2402_1_20 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_524 ec23433_2402_1_346) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_835 I A C n r ℓ ec23433_2402_1_245 (ec23433_2402_1_20 n) ec23433_2402_1_524 ec23433_2402_1_346 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_291 ec23433_2402_1_245 (ec23433_2402_1_772 I A C n r ℓ) (ec23433_2402_1_829 I A C n r ℓ)) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_16 (ec23433_2402_1_20 n) ec23433_2402_1_181 (ec23433_2402_1_919 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_953 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 20492)) ec23433_2402_1_345) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_345 Bool.true (nat_lit 20492) (ec23433_2402_1_944 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_968 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_370 ec23433_2402_1_555) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_370 ec23433_2402_1_555 Bool.true Bool.true (ec23433_2402_1_953 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_969 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (ec23433_2402_1_463 I A C r ℓ) (ec23433_2402_1_343 I A C ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_430 ec23433_2402_1_495) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_830 I A C n r ℓ (ec23433_2402_1_463 I A C r ℓ) (ec23433_2402_1_343 I A C ℓ) ec23433_2402_1_430 ec23433_2402_1_495 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_194 (ec23433_2402_1_463 I A C r ℓ) (ec23433_2402_1_607 n) (ec23433_2402_1_893 I A C n r ℓ)) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_233 (ec23433_2402_1_343 I A C ℓ) (ec23433_2402_1_723 I A C n r ℓ) (ec23433_2402_1_880 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_970 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_283 I A C) (ec23433_2402_1_213 r ℓ))) (Nat.add ec23433_2402_1_453 ec23433_2402_1_469) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_838 I A C n r ℓ (ec23433_2402_1_283 I A C) (ec23433_2402_1_213 r ℓ) ec23433_2402_1_453 ec23433_2402_1_469 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_211 (ec23433_2402_1_283 I A C) (ec23433_2402_1_679 I A C n r ℓ) (ec23433_2402_1_889 I A C n r ℓ)) (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_223 (ec23433_2402_1_213 r ℓ) (ec23433_2402_1_712 I A C n r ℓ) (ec23433_2402_1_884 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_975 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec23433_2402_1_20 n) (ec23433_2402_1_125 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_342 ec23433_2402_1_520) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_835 I A C n r ℓ (ec23433_2402_1_20 n) (ec23433_2402_1_125 I A C) ec23433_2402_1_342 ec23433_2402_1_520 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_16 (ec23433_2402_1_20 n) ec23433_2402_1_181 (ec23433_2402_1_919 I A C n r ℓ)) (ec23433_2402_1_870 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_977 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_125 I A C) ec23433_2402_1_258) (Nat.add ec23433_2402_1_520 ec23433_2402_1_385) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_834 I A C n r ℓ (ec23433_2402_1_125 I A C) ec23433_2402_1_258 ec23433_2402_1_520 ec23433_2402_1_385 (ec23433_2402_1_870 I A C n r ℓ) (ec23433_2402_1_840 I A C n r ℓ (nat_lit 1) (ec23433_2402_1_918 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_983 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_524 ec23433_2402_1_346) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_952 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec23433_2402_1_236 n (ec23433_2402_1_137 I A ec_h0 ec_h2 C n r h) ec23433_2402_1_849)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_986 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (ec23433_2402_1_463 I A C r ℓ) ec23433_2402_1_435 → @Eq.{1} Real (ec23433_2402_1_463 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_283 I A C) (ec23433_2402_1_213 r ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_612 ec23433_2402_1_435) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_832 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_283 I A C) (ec23433_2402_1_213 r ℓ)) (ec23433_2402_1_463 I A C r ℓ) ec23433_2402_1_612 ec23433_2402_1_435 (ec23433_2402_1_970 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_990 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_343 I A C ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_246 I A C) (ec23433_2402_1_113 ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_490 ec23433_2402_1_638) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23433_2402_1_827 I A C n r ℓ) (ec23433_2402_1_343 I A C ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_246 I A C) (ec23433_2402_1_113 ℓ)) ec23433_2402_1_490 ec23433_2402_1_638 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_233 (ec23433_2402_1_343 I A C ℓ) (ec23433_2402_1_723 I A C n r ℓ) (ec23433_2402_1_880 I A C n r ℓ)) (ec23433_2402_1_834 I A C n r ℓ (ec23433_2402_1_246 I A C) (ec23433_2402_1_113 ℓ) ec23433_2402_1_499 ec23433_2402_1_514 (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_250 (ec23433_2402_1_246 I A C) (ec23433_2402_1_750 I A C n r ℓ) (ec23433_2402_1_875 I A C n r ℓ)) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_257 (ec23433_2402_1_113 ℓ) (ec23433_2402_1_757 I A C n r ℓ) (ec23433_2402_1_871 I A C n r ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_993 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_601) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_601 Bool.false (nat_lit 12799) (ec23433_2402_1_983 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_996 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_342 ec23433_2402_1_520) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_975 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false n (ec23433_2402_1_97 I A C) (ec23433_2402_1_128 I A ec_h0 ec_h2 C n r h) (ec23433_2402_1_850 I A ec_h0 ec_h2 C n r h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1000 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_606 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_618 ec23433_2402_1_606) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_618 ec23433_2402_1_606 Bool.false Bool.false (ec23433_2402_1_993 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1004 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_592) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_592 Bool.false (nat_lit 12799) (ec23433_2402_1_996 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1028 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23433_2402_1_80 ec23433_2402_1_49)) (Nat.add ec23433_2402_1_416 ec23433_2402_1_412) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_838 I A C n r ℓ ec23433_2402_1_80 ec23433_2402_1_49 ec23433_2402_1_416 ec23433_2402_1_412 (ec23433_2402_1_837 I A C n r ℓ ec23433_2402_1_56 ec23433_2402_1_397 (nat_lit 1) (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_146 ec23433_2402_1_56 (ec23433_2402_1_536 n) (ec23433_2402_1_901 I A C n r ℓ))) (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_157 ec23433_2402_1_49 (ec23433_2402_1_557 n) (ec23433_2402_1_897 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1032 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_54 ec23433_2402_1_371 → @Eq.{1} Real ec23433_2402_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23433_2402_1_80 ec23433_2402_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_580 ec23433_2402_1_371) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_832 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23433_2402_1_80 ec23433_2402_1_49) ec23433_2402_1_54 ec23433_2402_1_580 ec23433_2402_1_371 (ec23433_2402_1_1028 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1034 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE (ec23433_2402_1_246 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_125 I A C) ec23433_2402_1_258) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_501 ec23433_2402_1_615) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_835 I A C n r ℓ (ec23433_2402_1_246 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_125 I A C) ec23433_2402_1_258) ec23433_2402_1_501 ec23433_2402_1_615 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_250 (ec23433_2402_1_246 I A C) (ec23433_2402_1_750 I A C n r ℓ) (ec23433_2402_1_875 I A C n r ℓ)) (ec23433_2402_1_977 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1035 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_56 ec23433_2402_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_360 ec23433_2402_1_395) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_832 I A C n r ℓ ec23433_2402_1_248 ec23433_2402_1_56 ec23433_2402_1_360 ec23433_2402_1_395 (ec23433_2402_1_917 I A C n r ℓ) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_146 ec23433_2402_1_56 (ec23433_2402_1_536 n) (ec23433_2402_1_901 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1036 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_360 ec23433_2402_1_395) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1035 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1037 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec23433_2402_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23433_2402_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_383 ec23433_2402_1_431) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_835 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec23433_2402_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23433_2402_1_49) ec23433_2402_1_383 ec23433_2402_1_431 (ec23433_2402_1_837 I A C n r ℓ ec23433_2402_1_248 ec23433_2402_1_360 (nat_lit 594) (ec23433_2402_1_917 I A C n r ℓ)) (ec23433_2402_1_836 I A C n r ℓ ec23433_2402_1_49 ec23433_2402_1_406 (nat_lit 256) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_157 ec23433_2402_1_49 (ec23433_2402_1_557 n) (ec23433_2402_1_897 I A C n r ℓ)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1038 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_383 ec23433_2402_1_431) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1037 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1040 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_556) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_556 Bool.false (nat_lit 12799) (ec23433_2402_1_1036 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1041 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 49)) ec23433_2402_1_571) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_571 Bool.false (nat_lit 49) (ec23433_2402_1_1038 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1049 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_704 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_583 ec23433_2402_1_704) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_583 ec23433_2402_1_704 Bool.false Bool.false (ec23433_2402_1_1041 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1052 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real (ec23433_2402_1_463 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_283 I A C) (ec23433_2402_1_213 r ℓ)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_612 ec23433_2402_1_435) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_986 I A C n r ℓ (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_194 (ec23433_2402_1_463 I A C r ℓ) (ec23433_2402_1_607 n) (ec23433_2402_1_893 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1054 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec23433_2402_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23433_2402_1_248) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_353 ec23433_2402_1_389) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_947 I A C n r ℓ (ec23433_2402_1_840 I A C n r ℓ (nat_lit 100) (ec23433_2402_1_918 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1055 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_353 ec23433_2402_1_389) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1054 I A C n r ℓ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1057 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 296)) ec23433_2402_1_550) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_550 Bool.true (nat_lit 296) (ec23433_2402_1_1055 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1060 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_639 ec23433_2402_1_631) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_941 I A C n r ℓ (ec23433_2402_1_946 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1064 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_717 ec23433_2402_1_716) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_717 ec23433_2402_1_716 Bool.false Bool.false (ec23433_2402_1_1060 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1065 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_612 ec23433_2402_1_435) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1052 I A C n r ℓ ((ec23433_2402_1_407 I A C r ℓ).2.2.2.2.2.2.1 (ec23433_2402_1_876 I A ec_h0 ec_h2 C n r h ℓ hp))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1069 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_670) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_670 Bool.false (nat_lit 12799) (ec23433_2402_1_1065 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1075 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_671 ec23433_2402_1_674) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_671 ec23433_2402_1_674 Bool.false Bool.false (ec23433_2402_1_1069 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1080 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), @Eq.{1} Real ec23433_2402_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23433_2402_1_80 ec23433_2402_1_49) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_580 ec23433_2402_1_371) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1032 I A C n r ℓ (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_98 ec23433_2402_1_54 (ec23433_2402_1_480 n) (ec23433_2402_1_905 I A C n r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1081 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_580 ec23433_2402_1_371) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1080 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1084 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_501 ec23433_2402_1_615) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_1034 I A C n r ℓ (ec23433_2402_1_75 (nat_lit 1) (ec23433_2402_1_240 I A C) (ec23433_2402_1_97 I A C) (ec23433_2402_1_143 (ec23433_2402_1_498 I A C) (Nat.add ec23433_2402_1_205 ec23433_2402_1_486) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_240 I A C) (nat_lit 0) ec23433_2402_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23433_2402_1_529 I A C)) (ec23433_2402_1_534 I A C (nat_lit 1) (ec23433_2402_1_240 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23433_2402_1_733 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec23433_2402_1_538 I A C ec23433_2402_1_205 ec23433_2402_1_486 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_529 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_97 I A C) (nat_lit 0) ec23433_2402_1_196 (ec23433_2402_1_541 I A C) (ec23433_2402_1_530 I A C ec23433_2402_1_59 (ec23433_2402_1_97 I A C) (ec23433_2402_1_372 I A C) (ec23433_2402_1_531 I A C)) (ec23433_2402_1_852 I A ec_h0 ec_h2 C n r h)) (ec23433_2402_1_538 I A C ec23433_2402_1_198 ec23433_2402_1_366 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_529 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_119 (nat_lit 0) ec23433_2402_1_172 (ec23433_2402_1_541 I A C) (ec23433_2402_1_530 I A C ec23433_2402_1_27 ec23433_2402_1_119 (ec23433_2402_1_264 I A C) (ec23433_2402_1_696 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_119 (ec23433_2402_1_112 ec23433_2402_1_119 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23433_2402_1_119 ec23433_2402_1_83 ec23433_2402_1_273)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23433_2402_1_529 I A C) (ec23433_2402_1_214 I A C) (ec23433_2402_1_240 I A C) ec23433_2402_1_277 ec23433_2402_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23433_2402_1_529 I A C) (ec23433_2402_1_97 I A C) ec23433_2402_1_119 ec23433_2402_1_200 ec23433_2402_1_173 (ec23433_2402_1_534 I A C ec23433_2402_1_59 (ec23433_2402_1_97 I A C) (ec23433_2402_1_372 I A C) (ec23433_2402_1_531 I A C)) (ec23433_2402_1_534 I A C ec23433_2402_1_27 ec23433_2402_1_119 (ec23433_2402_1_264 I A C) (ec23433_2402_1_696 I A C))) (ec23433_2402_1_530 I A C (nat_lit 1) (ec23433_2402_1_240 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23433_2402_1_733 I A C)) (ec23433_2402_1_153 I A C))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) (Nat.add ec23433_2402_1_365 ec23433_2402_1_278) (ec23433_2402_1_240 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23433_2402_1_97 I A C)) (ec23433_2402_1_111 (nat_lit 1)) (Nat.mul (nat_lit 2) ec23433_2402_1_195) (ec23433_2402_1_532 I A C (nat_lit 1) (ec23433_2402_1_240 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23433_2402_1_740 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_528 I A C) (ec23433_2402_1_97 I A C) ec23433_2402_1_195 (nat_lit 2) (ec23433_2402_1_535 I A C ec23433_2402_1_71 (ec23433_2402_1_97 I A C) (ec23433_2402_1_374 I A C) (ec23433_2402_1_527 I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_528 I A C) ec23433_2402_1_365 ec23433_2402_1_278 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23433_2402_1_528 I A C) (ec23433_2402_1_240 I A C) (ec23433_2402_1_214 I A C) ec23433_2402_1_130 ec23433_2402_1_274 (ec23433_2402_1_535 I A C (nat_lit 1) (ec23433_2402_1_240 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23433_2402_1_740 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23433_2402_1_528 I A C) (ec23433_2402_1_97 I A C) ec23433_2402_1_119 ec23433_2402_1_201 ec23433_2402_1_175 (ec23433_2402_1_694 I A C) (ec23433_2402_1_532 I A C ec23433_2402_1_8 ec23433_2402_1_119 (ec23433_2402_1_271 I A C) (ec23433_2402_1_695 I A C))) (ec23433_2402_1_153 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_528 I A C) ec23433_2402_1_119 (ec23433_2402_1_97 I A C) ec23433_2402_1_162 ec23433_2402_1_201 (ec23433_2402_1_535 I A C ec23433_2402_1_8 ec23433_2402_1_119 (ec23433_2402_1_271 I A C) (ec23433_2402_1_695 I A C)) (ec23433_2402_1_694 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) (Nat.add ec23433_2402_1_263 ec23433_2402_1_391) ec23433_2402_1_119 (ec23433_2402_1_97 I A C) (ec23433_2402_1_118 ec23433_2402_1_57) (ec23433_2402_1_116 ec23433_2402_1_19) (ec23433_2402_1_472 I A C ec23433_2402_1_57 ec23433_2402_1_119 (ec23433_2402_1_254 I A C) (ec23433_2402_1_474 I A C)) (ec23433_2402_1_468 I A C ec23433_2402_1_19 (ec23433_2402_1_97 I A C) ec23433_2402_1_178 (ec23433_2402_1_668 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec23433_2402_1_485 I A C ec23433_2402_1_263 ec23433_2402_1_391 Bool.false Bool.true (ec23433_2402_1_484 I A C ec23433_2402_1_119 ec23433_2402_1_83 ec23433_2402_1_190 ec23433_2402_1_124 (ec23433_2402_1_468 I A C ec23433_2402_1_57 ec23433_2402_1_119 (ec23433_2402_1_254 I A C) (ec23433_2402_1_474 I A C)) (ec23433_2402_1_731 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec23433_2402_1_119 ec23433_2402_1_83 ec23433_2402_1_273)) (ec23433_2402_1_485 I A C ec23433_2402_1_255 ec23433_2402_1_203 Bool.false Bool.true (ec23433_2402_1_484 I A C ec23433_2402_1_120 (ec23433_2402_1_97 I A C) ec23433_2402_1_180 ec23433_2402_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23433_2402_1_473 I A C) ec23433_2402_1_83 ec23433_2402_1_126 (nat_lit 10) (ec23433_2402_1_468 I A C (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec23433_2402_1_713 I A C))) (ec23433_2402_1_472 I A C ec23433_2402_1_19 (ec23433_2402_1_97 I A C) ec23433_2402_1_178 (ec23433_2402_1_668 I A C)) (ec23433_2402_1_147 n (ec23433_2402_1_97 I A C) (ec23433_2402_1_147 ec23433_2402_1_236 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23433_2402_1_236 ec23433_2402_1_120 ec23433_2402_1_312) (ec23433_2402_1_137 I A ec_h0 ec_h2 C n r h)) (ec23433_2402_1_128 I A ec_h0 ec_h2 C n r h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23433_2402_1_473 I A C) ec23433_2402_1_171 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_473 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_473 I A C)) (ec23433_2402_1_731 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1085 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_655) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_655 Bool.false (nat_lit 12799) (ec23433_2402_1_1081 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1087 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ (nat_lit 12799)) ec23433_2402_1_673) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ ec23433_2402_1_673 Bool.false (nat_lit 12799) (ec23433_2402_1_1084 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1092 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_565 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_662 ec23433_2402_1_565) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_662 ec23433_2402_1_565 Bool.false Bool.false (ec23433_2402_1_1085 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1096 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_618 ec23433_2402_1_606) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_1000 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1004 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1100 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_370 ec23433_2402_1_555) (Bool.or Bool.true Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_968 I A C n r ℓ (ec23433_2402_1_1057 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1116 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_662 ec23433_2402_1_565) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1092 I A C n r ℓ (ec23433_2402_1_1040 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1117 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_583 ec23433_2402_1_704) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_1049 I A C n r ℓ (ec23433_2402_1_1096 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1118 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) ec23433_2402_1_841 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_744 ec23433_2402_1_841) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ ec23433_2402_1_744 ec23433_2402_1_841 Bool.false Bool.true (ec23433_2402_1_1117 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1120 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_671 ec23433_2402_1_674) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1075 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1087 I A ec_h0 ec_h2 C n r h ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1122 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add ec23433_2402_1_717 ec23433_2402_1_716) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1064 I A C n r ℓ (ec23433_2402_1_1116 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1129 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_440 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1130 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_439 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1143 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_313 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1144 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_240 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_74 ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_240 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_74 ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_240 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_74 ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_240 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_240 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_74 ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_74 ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_240 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_74 ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_240 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_74 ℓ))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_298 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1145 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_440 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1146 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k : Nat) («s» : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.mul (Nat.succ n_1) k) «s» :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_831 I A C n r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1147 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_827 I A C n r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ ec23433_2402_1_833 I A C n r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1148 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_1145 I A C r ℓ) (ec23433_2402_1_1143 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec23433_2402_1_1143 I A C ℓ) (ec23433_2402_1_1145 I A C r ℓ) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1149 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_1143 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_1145 I A C r ℓ) (ec23433_2402_1_1143 I A C ℓ) ((ec23433_2402_1_407 I A C r ℓ).1 (ec23433_2402_1_114 I A C ec23433_2402_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (ec23433_2402_1_212 r ℓ (ec23433_2402_1_866 I A ec_h0 ec_h2 C n r h ℓ hp))) (ec23433_2402_1_1148 I A C r ℓ h_1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1150 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) → False :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 917572) ec23433_2402_1_300 (ec23433_2402_1_779 I A C n r ℓ) (Nat.add ec23433_2402_1_842 ec23433_2402_1_848) (ec23433_2402_1_1147 I A C n r ℓ ec23433_2402_1_842 ec23433_2402_1_848 Bool.true Bool.true (ec23433_2402_1_1147 I A C n r ℓ ec23433_2402_1_720 ec23433_2402_1_774 Bool.true Bool.false (ec23433_2402_1_1147 I A C n r ℓ ec23433_2402_1_637 ec23433_2402_1_647 Bool.false Bool.true (ec23433_2402_1_1146 I A C n r ℓ ec23433_2402_1_635 Bool.false (nat_lit 12799) (ec23433_2402_1_835 I A C n r ℓ (ec23433_2402_1_113 ℓ) (ec23433_2402_1_1141 r ℓ) ec23433_2402_1_507 ec23433_2402_1_466 (ec23433_2402_1_826 I A C n r ℓ ec23433_2402_1_257 (ec23433_2402_1_113 ℓ) (ec23433_2402_1_757 I A C n r ℓ) (ec23433_2402_1_871 I A C n r ℓ)) (ec23433_2402_1_828 I A C n r ℓ ec23433_2402_1_223 (ec23433_2402_1_1141 r ℓ) (ec23433_2402_1_712 I A C n r ℓ) (ec23433_2402_1_884 I A C n r ℓ)) (ec23433_2402_1_75 (nat_lit 0) (ec23433_2402_1_87 ℓ) (ec23433_2402_1_1142 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23433_2402_1_87 ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23433_2402_1_87 ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec23433_2402_1_1143 I A C ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec23433_2402_1_1144 I A C ℓ).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23433_2402_1_215 I A C)).1) (ec23433_2402_1_1149 I A ec_h0 ec_h2 C n r h ℓ hp h_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) (Nat.add ec23433_2402_1_359 ec23433_2402_1_166) (ec23433_2402_1_87 ℓ) (ec23433_2402_1_1142 r ℓ) ec23433_2402_1_172 ec23433_2402_1_200 (ec23433_2402_1_707 r ℓ) (ec23433_2402_1_667 r ℓ) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec23433_2402_1_464 r ℓ ec23433_2402_1_359 ec23433_2402_1_166 Bool.false Bool.false (ec23433_2402_1_844 r ℓ) (ec23433_2402_1_481 r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_148 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23433_2402_1_456 r ℓ) r ec23433_2402_1_148 (ec23433_2402_1_728 r ℓ)) (ec23433_2402_1_467 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r) (Nat.add ec23433_2402_1_216 ec23433_2402_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_85 ec23433_2402_1_6) (nat_lit 0) (ec23433_2402_1_270 r ec23433_2402_1_6 r ec23433_2402_1_156 (ec23433_2402_1_272 r)) (ec23433_2402_1_279 r) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_267 r) ec23433_2402_1_216 ec23433_2402_1_135 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_267 r) ec23433_2402_1_83 r ec23433_2402_1_96 ec23433_2402_1_131 (ec23433_2402_1_270 r (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec23433_2402_1_544 r)) (ec23433_2402_1_266 r ec23433_2402_1_6 r ec23433_2402_1_156 (ec23433_2402_1_272 r)) (ec23433_2402_1_138 I A ec_h0 ec_h2 C n r h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_267 r) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 (nat_lit 0) ec23433_2402_1_94 (ec23433_2402_1_279 r) (ec23433_2402_1_266 r (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec23433_2402_1_544 r)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec23433_2402_1_1100 I A C n r ℓ)) (ec23433_2402_1_1122 I A C n r ℓ)) (ec23433_2402_1_1118 I A ec_h0 ec_h2 C n r h ℓ (ec23433_2402_1_1147 I A C n r ℓ ec23433_2402_1_732 ec23433_2402_1_751 Bool.true Bool.false (ec23433_2402_1_1147 I A C n r ℓ ec23433_2402_1_686 ec23433_2402_1_625 Bool.false Bool.true (ec23433_2402_1_1146 I A C n r ℓ ec23433_2402_1_682 Bool.false (nat_lit 12799) (ec23433_2402_1_990 I A C n r ℓ ((ec23433_2402_1_1144 I A C ℓ).2.2.2.2.2.1 (ec23433_2402_1_1149 I A ec_h0 ec_h2 C n r h ℓ hp h_1)))) (ec23433_2402_1_1146 I A C n r ℓ ec23433_2402_1_614 Bool.true (nat_lit 12799) (ec23433_2402_1_969 I A C n r ℓ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec23433_2402_1_1145 I A C r ℓ) (ec23433_2402_1_1143 I A C ℓ) (ec23433_2402_1_1148 I A C r ℓ h_1) (ec23433_2402_1_876 I A ec_h0 ec_h2 C n r h ℓ hp))))) (ec23433_2402_1_1120 I A ec_h0 ec_h2 C n r h ℓ hp)))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1151 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) (ec23433_2402_1_1150 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1152 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ))) (@ec23433_2402_1_35 (@LE.le.{0} Real Real.instLE (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) (fun (_a : Prop) ↦ _a) (@propext (@LE.le.{0} Real Real.instLE (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ)) (@Real.exp_le_exp (ec23433_2402_1_313 I A C ℓ) (ec23433_2402_1_440 I A C r ℓ))))) (ec23433_2402_1_1151 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1153 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Trans.trans.{0, 0, 0, 1, 1, 1} Real Real Real (@Eq.{1} Real) (@LE.le.{0} Real Real.instLE) (@LE.le.{0} Real Real.instLE) (@instTransEq.{0, 1, 1} Real Real (@LE.le.{0} Real Real.instLE)) (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) (@Eq.mpr.{0} (@Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_333 I A C ℓ)) (@Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_356 I A C ℓ)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_333 I A C ℓ)) (@Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_356 I A C ℓ))) (@ec23433_2402_1_12 (ec23433_2402_1_333 I A C ℓ) (ec23433_2402_1_356 I A C ℓ) (fun (_a : Real) ↦ @Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) _a) (Real.exp_nat_mul (ec23433_2402_1_74 ℓ) (ec23433_2402_1_215 I A C)))) (@Eq.mpr.{0} (@Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_356 I A C ℓ)) (@Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_184 (ec23433_2402_1_186 ℓ) (ec23433_2402_1_215 I A C))) ((by (try delta Real.instNatCast); exact (@ec23433_2402_1_12 (Real.exp (Real.log (ec23433_2402_1_186 ℓ))) (ec23433_2402_1_186 ℓ) (fun (_a : Real) ↦ @Eq.{1} Real (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_184 _a (ec23433_2402_1_215 I A C))) (@Real.exp_log (ec23433_2402_1_186 ℓ) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec23433_2402_1_21) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (ec23433_2402_1_186 ℓ)) (@LT.lt.{0} Nat instLTNat ec23433_2402_1_72 ℓ) (@Nat.cast_pos.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ℓ) (@Nat.Prime.pos ℓ hp)))))) (@Eq.refl.{1} Real (ec23433_2402_1_427 I A C ℓ)))) (ec23433_2402_1_1152 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1154 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_427 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ)) ((by (try delta AddGroupWithOne.toAddMonoidWithOne Ring.toAddGroupWithOne Real.instRing); exact (@ec23433_2402_1_12 (ec23433_2402_1_161 (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_427 I A C ℓ) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) _a (ec23433_2402_1_446 I A C r ℓ)) (@Nat.cast_pow.{0} Real Real.semiring ℓ (ec23433_2402_1_215 I A C))))) (ec23433_2402_1_1153 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1155 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_603 I A C r ℓ (ec23433_2402_1_1154 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1156 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_603 I A C r ℓ (ec23433_2402_1_1155 I A ec_h0 ec_h2 C n r h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1157 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_307 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1158 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1159 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_327 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1160 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_390 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1161 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_678 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1162 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1161 I A C ℓ a

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1163 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat), Nat.Prime ℓ → @NeZero.{0} Nat ec23433_2402_1_15 (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_650 I A C ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1164 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_440 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1165 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_446 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1166 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ @ZMod.val (ec23433_2402_1_1157 I A C ℓ) a

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1167 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_140 (ec23433_2402_1_1166 I A C ℓ a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1168 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_33 (ec23433_2402_1_1166 I A C ℓ a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1169 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_41 (ec23433_2402_1_1167 I A C ℓ a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1170 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ @ZMod.cast.{0} Int (@Ring.toAddGroupWithOne.{0} Int Int.instRing) (ec23433_2402_1_1157 I A C ℓ) a

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1171 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1158 I A C ℓ (ec23433_2402_1_1168 I A C ℓ a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1172 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) {b c : ZMod (ec23433_2402_1_307 I A C ℓ)}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1171 I A C ℓ a) b → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) b c → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1171 I A C ℓ a) c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ @ec23433_2402_1_311 I A C ℓ (ec23433_2402_1_1171 I A C ℓ a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_1173 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → ∀ (a : ZMod (ec23433_2402_1_307 I A C ℓ)), @Exists.{1} Int fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1158 I A C ℓ z) a) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1164 I A C r ℓ) z) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ @Exists.intro.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1158 I A C ℓ z) a) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1164 I A C r ℓ) z)) (ec23433_2402_1_1168 I A C ℓ a) (@And.intro (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1171 I A C ℓ a) a) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1164 I A C r ℓ) (ec23433_2402_1_1168 I A C ℓ a)) (@of_eq_true (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1171 I A C ℓ a) a) (@Eq.trans.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1171 I A C ℓ a) a) (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) a a) True (@ec23433_2402_1_336 I A C ℓ (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1171 I A C ℓ a)) (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) a) (@ec23433_2402_1_543 I A C ℓ (ec23433_2402_1_1171 I A C ℓ a) a (@Eq.{1} (ZMod (ec23433_2402_1_1157 I A C ℓ))) (@ec23433_2402_1_1172 I A C ℓ a (ec23433_2402_1_1162 I A C ℓ a) (ec23433_2402_1_1159 I A C ℓ a) (@ec23433_2402_1_1172 I A C ℓ a (ec23433_2402_1_1158 I A C ℓ (ec23433_2402_1_1170 I A C ℓ a)) (ec23433_2402_1_1162 I A C ℓ a) (@congrArg.{1, 1} Int (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1168 I A C ℓ a) (ec23433_2402_1_1170 I A C ℓ a) (ec23433_2402_1_1158 I A C ℓ) (@ZMod.natCast_val.{0} (ec23433_2402_1_1157 I A C ℓ) Int Int.instRing (ec23433_2402_1_1163 I A C ℓ hp) a)) (@ZMod.intCast_cast.{0} (ec23433_2402_1_1157 I A C ℓ) (ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_537 I A C ℓ) a)) (@congrFun.{1, 1} (ZMod (ec23433_2402_1_1157 I A C ℓ)) (fun (a : ZMod (ec23433_2402_1_1157 I A C ℓ)) ↦ ZMod (ec23433_2402_1_1157 I A C ℓ)) (ec23433_2402_1_1161 I A C ℓ) (ec23433_2402_1_1159 I A C ℓ) (@ZMod.cast_id' (ec23433_2402_1_1157 I A C ℓ)) a))) a) (ec23433_2402_1_325 I A C ℓ a))) (@Iff.mpr (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_1164 I A C r ℓ) (ec23433_2402_1_1168 I A C ℓ a)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (ec23433_2402_1_1168 I A C ℓ a))) (ec23433_2402_1_1165 I A C r ℓ)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.iff_abs (ec23433_2402_1_1164 I A C r ℓ) (ec23433_2402_1_1168 I A C ℓ a)) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec23433_2402_1_41 (ec23433_2402_1_40 (ec23433_2402_1_1168 I A C ℓ a))) (ec23433_2402_1_1165 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_1169 I A C ℓ a) (ec23433_2402_1_1165 I A C r ℓ)) ((by (try delta Real.instIntCast); exact (@ec23433_2402_1_12 (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec23433_2402_1_37) (ec23433_2402_1_1168 I A C ℓ a)) (ec23433_2402_1_1167 I A C ℓ a) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec23433_2402_1_41 _a) (ec23433_2402_1_1165 I A C r ℓ)) (@Int.cast_natCast.{0} Real ec23433_2402_1_37 (ec23433_2402_1_1166 I A C ℓ a))))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec23433_2402_1_1169 I A C ℓ a) (ec23433_2402_1_1165 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_1167 I A C ℓ a) (ec23433_2402_1_1165 I A C r ℓ)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec23433_2402_1_1169 I A C ℓ a) (ec23433_2402_1_1165 I A C r ℓ)) (@LE.le.{0} Real Real.instLE (ec23433_2402_1_1167 I A C ℓ a) (ec23433_2402_1_1165 I A C r ℓ))) (@ec23433_2402_1_12 (ec23433_2402_1_1169 I A C ℓ a) (ec23433_2402_1_1167 I A C ℓ a) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec23433_2402_1_1165 I A C r ℓ)) (@abs_of_nonneg.{0} Real Real.lattice Real.instAddGroup (ec23433_2402_1_1167 I A C ℓ a) ec23433_2402_1_73 (@Nat.cast_nonneg.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (ec23433_2402_1_1166 I A C ℓ a))))) (@LE.le.trans.{0} Real ec23433_2402_1_21 (ec23433_2402_1_1167 I A C ℓ a) (ec23433_2402_1_1160 I A C ℓ) (ec23433_2402_1_1165 I A C r ℓ) (@Iff.mpr (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_1167 I A C ℓ a) (ec23433_2402_1_1160 I A C ℓ)) (@LE.le.{0} Nat instLENat (ec23433_2402_1_1166 I A C ℓ a) (ec23433_2402_1_1157 I A C ℓ)) (@Nat.cast_le.{0} Real ec23433_2402_1_65 Real.partialOrder ec23433_2402_1_73 Real.instZeroLEOneClass ec23433_2402_1_170 (ec23433_2402_1_1166 I A C ℓ a) (ec23433_2402_1_1157 I A C ℓ)) (@ec23433_2402_1_3 (ec23433_2402_1_1166 I A C ℓ a) (ec23433_2402_1_1157 I A C ℓ) (@ZMod.val_lt (ec23433_2402_1_1157 I A C ℓ) (ec23433_2402_1_1163 I A C ℓ hp) a))) (ec23433_2402_1_1156 I A ec_h0 ec_h2 C n r h ℓ hp))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1174 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1175 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → A → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (a : A) ↦ ec23433_2402_1_1174 I A C ℓ (ec23433_2402_1_53 I A u a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1177 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1178 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → I → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (i : I) ↦ ec23433_2402_1_1177 I A C ℓ (ec23433_2402_1_52 I A u i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1180 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1181 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → I → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (i : I) ↦ ec23433_2402_1_1180 I A C ℓ (ec23433_2402_1_52 I A u i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1182 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → I → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I) ↦ @Classical.choose.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1180 I A C ℓ z) (ec23433_2402_1_1181 I A C u ℓ i)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1181 I A C u ℓ i))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1183 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1184 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → A → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (a : A) ↦ ec23433_2402_1_1183 I A C ℓ (ec23433_2402_1_53 I A u a)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1185 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) ↦ @Classical.choose.{1} Int (fun (z : Int) ↦ And (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_1183 I A C ℓ z) (ec23433_2402_1_1184 I A C u ℓ a)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) z)) (ec23433_2402_1_1173 I A ec_h0 ec_h2 C n r h ℓ hp (ec23433_2402_1_1184 I A C u ℓ a))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1186 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → (A → I → Int) → (A → Int) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.mk I A (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1187 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_43 I (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1188 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_42 I A C (ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1190 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_100 (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1194 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_548 I (ec23433_2402_1_1187 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1199 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_681 I A C ℓ (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1202 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_721 I A C ℓ (ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1212 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_758 I A C ℓ (ec23433_2402_1_1202 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1221 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_439 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1223 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_622 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1224 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_437 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1225 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_440 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1228 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1229 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → I → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I) ↦ ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp i

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1231 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1232 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) ↦ ec23433_2402_1_1185 I A ec_h0 ec_h2 C n r u h ℓ hp a

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1234 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1235 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → I → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (i : I) ↦ ec23433_2402_1_1182 I A ec_h0 ec_h2 C n r u h ℓ hp i

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1241 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1242 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_440 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1243 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (a : A) ↦ ec23433_2402_1_1185 I A ec_h0 ec_h2 C n r u h ℓ hp a

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1252 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_688 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1253 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_749 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1254 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_752 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1255 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_307 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1257 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) ↦ ec23433_2402_1_39 I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1258 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → I → Int :=
  fun (I A : Type) ↦ ec23433_2402_1_14 I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1259 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) ↦ ec23433_2402_1_7 I A

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1260 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_42 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1261 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_722 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1263 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_424 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1264 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_405 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1265 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_658 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1266 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_721 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1267 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1268 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_307 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1269 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_448 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1270 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_687 I A C u ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1272 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_438 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1273 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_104 I A ec_h0 ec_h1 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1274 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_824 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1275 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_839 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1276 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec23433_2402_1_115 I A ec_h0 ec_h1 ec_h2 C u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1278 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1188 I A ec_h0 ec_h2 C n r u h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1279 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1185 I A ec_h0 ec_h2 C n r u h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1280 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → (A → I → Int) → (A → Int) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1186 I A ec_h0 ec_h2 C n r u h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1281 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_1190 I A ec_h0 ec_h2 C n r u h ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1283 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1261 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1284 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1267 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1285 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1266 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1286 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1263 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1288 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1264 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1289 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1265 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1290 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1268 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1291 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (c : Int) ↦ ec23433_2402_1_1285 I A C ℓ c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1292 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1269 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1294 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_1270 I A C u ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1295 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1272 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1296 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_1273 I A ec_h0 ec_h1 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1297 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1275 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1298 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1274 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1299 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec23433_2402_1_1276 I A ec_h0 ec_h1 ec_h2 C u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1301 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1281 I A ec_h0 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1302 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1280 I A ec_h0 ec_h2 C n r u h ℓ hp (ec23433_2402_1_1301 I A ec_h0 ec_h2 C n r u h ℓ hp c) (fun (a : A) (i : I) ↦ ec23433_2402_1_100 (ec23433_2402_1_1194 I A ec_h0 ec_h2 C n r u h ℓ hp (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.N I A C a i)) c) (ec23433_2402_1_1279 I A ec_h0 ec_h2 C n r u h ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1303 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1259 I A (ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1304 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → I → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1257 I A (ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1305 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1260 I A C (ec23433_2402_1_1304 I A ec_h0 ec_h2 C n r u h ℓ hp c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1306 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1296 I A ec_h0 ec_h1 ec_h2 C (ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1307 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1284 I A C ℓ (ec23433_2402_1_1303 I A ec_h0 ec_h2 C n r u h ℓ hp c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1309 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1284 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1310 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1288 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1312 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1289 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1313 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1283 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1314 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1290 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1315 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1286 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1316 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_1294 I A C u ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1318 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1295 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1319 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_1292 I A C r ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1320 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (c : Int) ↦ ec23433_2402_1_1291 I A C ℓ c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1321 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1297 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1322 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1298 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1323 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec23433_2402_1_1299 I A ec_h0 ec_h1 ec_h2 C u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1325 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1307 I A ec_h0 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1326 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1301 I A ec_h0 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1327 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1302 I A ec_h0 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1328 :
    (I A : Type) → (ec_h0 : Fintype.{0} I) → DecidableEq.{1} I → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (n r : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → (ℓ : Nat) → Nat.Prime ℓ → Int → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) (c : Int) ↦ ec23433_2402_1_1306 I A ec_h0 ec_h1 ec_h2 C n r u h ℓ hp c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1330 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1312 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1331 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1314 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1332 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1309 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1334 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1315 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1335 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1313 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1336 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_1310 I A C ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1337 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (c : Int) ↦ ec23433_2402_1_1320 I A C ℓ c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1338 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_1316 I A C u ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1339 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1322 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1340 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) (d : ZMod (ec23433_2402_1_307 I A C ℓ)) ↦ ec23433_2402_1_1321 I A C u ℓ d

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1341 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ ec23433_2402_1_1323 I A ec_h0 ec_h1 ec_h2 C u i

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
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
@[reducible] noncomputable def ec27162_7006_1_635 :
    Nat :=
  ec27162_7006_1_390 ec27162_7006_1_120

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


