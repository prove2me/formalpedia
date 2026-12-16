-- Prove2me | Definitions.hex_a2.hex_89.Def_OAIQ844VE380
-- name    : OAIQ844VE380
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:29:51.825385+00:00
-- url     : https://prove2.me/theorems/a28923b5-00a3-5140-892e-4dd61a25d608
-- title:
--   Definitions bundle OAIQ844VE380 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 340 declarations of OpenAI's Lean: 219 definitions and 121 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_18`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_30`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_38`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_42`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.ec98438_982_1_67`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1636`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1638`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1639`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1640`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1641`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1643`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1645`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1646`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1647`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1649`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1650`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1653`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1654`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1655`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1657`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1658`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1659`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1660`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1661`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1662`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1663`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1666`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1667`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1668`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1669`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1670` and 179 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE368`, `OAIQ844VE369`, `OAIQ844VE370`, `OAIQ844VE371` and `OAIQ844VE372` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE386`, `OAIQ844VE390` and `OAIQ844VE391`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Congruence.Defs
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d4.hex_df.Def_OAIQ844VE368
import Definitions.hex_40.hex_6d.Def_OAIQ844VE369
import Definitions.hex_5a.hex_90.Def_OAIQ844VE370
import Definitions.hex_18.hex_b3.Def_OAIQ844VE371
import Definitions.hex_1a.hex_5b.Def_OAIQ844VE372

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

theorem ec73979_3284_1_1624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1472 g p

theorem ec73979_3284_1_1626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1506 g p

theorem ec73979_3284_1_1627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1485 g T

theorem ec73979_3284_1_1630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1479 g p

theorem ec73979_3284_1_1633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1465 g p

theorem ec73979_3284_1_1634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1489 g p

@[reducible] noncomputable def ec73979_3284_1_1636 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1530 g p hp

theorem ec73979_3284_1_1637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1548 g p hp

@[reducible] noncomputable def ec73979_3284_1_1638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1508 g T p

@[reducible] noncomputable def ec73979_3284_1_1639 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1543 g p hp

@[reducible] noncomputable def ec73979_3284_1_1640 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1515 g p hp

@[reducible] noncomputable def ec73979_3284_1_1641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1541 g T p

theorem ec73979_3284_1_1642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1534 g p hp

@[reducible] noncomputable def ec73979_3284_1_1643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1527 g T p

theorem ec73979_3284_1_1644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1561 g T p

@[reducible] noncomputable def ec73979_3284_1_1645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1521 g T p

@[reducible] noncomputable def ec73979_3284_1_1646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1512 g T p

@[reducible] noncomputable def ec73979_3284_1_1647 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1538 g T p

theorem ec73979_3284_1_1648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1542 g p hp

@[reducible] noncomputable def ec73979_3284_1_1649 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1536 g p hp

@[reducible] noncomputable def ec73979_3284_1_1650 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1528 g T p

theorem ec73979_3284_1_1651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1553 g p hp

@[reducible] noncomputable def ec73979_3284_1_1652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1558 g T p

@[reducible] noncomputable def ec73979_3284_1_1653 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1514 g T p

@[reducible] noncomputable def ec73979_3284_1_1654 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1535 g p hp

@[reducible] noncomputable def ec73979_3284_1_1655 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1529 g p hp

theorem ec73979_3284_1_1656 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1547 g T p

@[reducible] noncomputable def ec73979_3284_1_1657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1537 g T p

@[reducible] noncomputable def ec73979_3284_1_1658 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1518 g p hp

@[reducible] noncomputable def ec73979_3284_1_1659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1546 g T p

@[reducible] noncomputable def ec73979_3284_1_1660 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1519 g T p

@[reducible] noncomputable def ec73979_3284_1_1661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1560 g T p

@[reducible] noncomputable def ec73979_3284_1_1662 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1513 g T p

@[reducible] noncomputable def ec73979_3284_1_1663 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1559 g p hp

theorem ec73979_3284_1_1664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1556 g T p

theorem ec73979_3284_1_1665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1523 g T p

@[reducible] noncomputable def ec73979_3284_1_1666 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1532 g p hp

@[reducible] noncomputable def ec73979_3284_1_1667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1509 g T p

@[reducible] noncomputable def ec73979_3284_1_1668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1520 g T p

@[reducible] noncomputable def ec73979_3284_1_1669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1540 g T p

@[reducible] noncomputable def ec73979_3284_1_1670 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1531 g p hp

@[reducible] noncomputable def ec73979_3284_1_1671 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1524 g p hp

@[reducible] noncomputable def ec73979_3284_1_1672 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1550 g p hp

@[reducible] noncomputable def ec73979_3284_1_1673 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1539 g T p

theorem ec73979_3284_1_1674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1555 g T p

@[reducible] noncomputable def ec73979_3284_1_1675 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1544 g T p

@[reducible] noncomputable def ec73979_3284_1_1676 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1516 g T p

@[reducible] noncomputable def ec73979_3284_1_1677 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1517 g T p

@[reducible] noncomputable def ec73979_3284_1_1678 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1554 g T p

@[reducible] noncomputable def ec73979_3284_1_1679 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1549 g T p

theorem ec73979_3284_1_1680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1526 g T p

@[reducible] noncomputable def ec73979_3284_1_1681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1551 g T p

@[reducible] noncomputable def ec73979_3284_1_1682 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1533 g p hp

@[reducible] noncomputable def ec73979_3284_1_1683 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1525 g p hp

@[reducible] noncomputable def ec73979_3284_1_1684 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1545 g T p

@[reducible] noncomputable def ec73979_3284_1_1685 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1507 g p hp

@[reducible] noncomputable def ec73979_3284_1_1686 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1557 g p hp

@[reducible] noncomputable def ec73979_3284_1_1687 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1510 g p hp

@[reducible] noncomputable def ec73979_3284_1_1688 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1522 g p hp

@[reducible] noncomputable def ec73979_3284_1_1689 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1511 g T p

theorem ec73979_3284_1_1690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1552 g T p

@[reducible] noncomputable def ec73979_3284_1_1691 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1564 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1692 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1563 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1693 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1565 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1694 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1568 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1695 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1566 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1696 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1567 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1697 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1570 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1698 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1569 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1699 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1573 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1700 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1575 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1701 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1572 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1702 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1571 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1703 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1574 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1704 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1576 g T p hp F U

@[reducible] noncomputable def ec73979_3284_1_1705 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1577 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1706 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1578 g ι z star p hp U

@[reducible] noncomputable def ec73979_3284_1_1707 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_1580 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_1708 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1583 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1709 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1581 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1710 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1582 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1711 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1584 g ι z star T p hp U

theorem ec73979_3284_1_1712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)), (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1562 g ι ec_h1 z z_1 → ec73979_3284_1_1559 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1531 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)) → ∀ (i : ι), ec73979_3284_1_1559 g p hp (fun (i_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1531 g p hp (z i i_1)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) (hjet : ∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1562 g ι ec_h1 z z_1 → ec73979_3284_1_1559 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1531 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)) (i : ι) ↦ hjet (z i) (@Iff.mpr (ec73979_3284_1_1562 g ι ec_h1 z (z i)) (@Exists.{1} ι fun (a : ι) ↦ And (ec73979_3284_1_175 ι ec_h1 a) (ec73979_3284_1_52 g (z a) (z i))) (@ec73979_3284_1_244 g ι ec_h1 z (z i)) (@Exists.intro.{1} ι (fun (a : ι) ↦ And (ec73979_3284_1_175 ι ec_h1 a) (ec73979_3284_1_52 g (z a) (z i))) i (@And.intro (ec73979_3284_1_175 ι ec_h1 i) (ec73979_3284_1_52 g (z i) (z i)) (@Finset.mem_univ.{0} ι ec_h1 i) (@rfl.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z i)))))

@[reducible] noncomputable def ec73979_3284_1_1714 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1628 g p

@[reducible] noncomputable def ec73979_3284_1_1715 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → @AlgHom.{0, 0, 0} (ZMod p) (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@AddMonoidAlgebra.algebra.{0, 0, 0} (ZMod p) (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@CommSemiring.toSemiring.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Algebra.id.{0} (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)) (ec73979_3284_1_541 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1623 g p

@[reducible] noncomputable def ec73979_3284_1_1718 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1635 g p

@[reducible] noncomputable def ec73979_3284_1_1720 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → @ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1619 g p

@[reducible] noncomputable def ec73979_3284_1_1721 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1610 g p

@[reducible] noncomputable def ec73979_3284_1_1723 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} (ZMod p) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_603 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_617 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_506 g p (ec73979_3284_1_508 p)) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1603 g p

@[reducible] noncomputable def ec73979_3284_1_1724 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @Algebra.{0, 0} (ZMod p) (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p)) (ec73979_3284_1_508 p) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_542 p) (ec73979_3284_1_130 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1616 g p

@[reducible] noncomputable def ec73979_3284_1_1725 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1670 g p hp

@[reducible] noncomputable def ec73979_3284_1_1726 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1653 g T p

@[reducible] noncomputable def ec73979_3284_1_1727 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1678 g T p

@[reducible] noncomputable def ec73979_3284_1_1728 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1696 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1729 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1705 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1730 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_1707 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_1731 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1706 g ι z star p hp U

@[reducible] noncomputable def ec73979_3284_1_1732 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1711 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1733 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1710 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1734 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1708 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1735 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1602 g p

theorem ec73979_3284_1_1736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1634 g p

@[reducible] noncomputable def ec73979_3284_1_1738 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1613 g p

@[reducible] noncomputable def ec73979_3284_1_1739 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1593 g p

@[reducible] noncomputable def ec73979_3284_1_1740 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1601 g p

@[reducible] noncomputable def ec73979_3284_1_1741 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1587 g p

@[reducible] noncomputable def ec73979_3284_1_1742 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1611 g p

@[reducible] noncomputable def ec73979_3284_1_1743 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1606 g p

@[reducible] noncomputable def ec73979_3284_1_1744 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_1618 g p

@[reducible] noncomputable def ec73979_3284_1_1745 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1605 g p

@[reducible] noncomputable def ec73979_3284_1_1746 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1629 g T

theorem ec73979_3284_1_1747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1630 g p

theorem ec73979_3284_1_1748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1586 g p

@[reducible] noncomputable def ec73979_3284_1_1749 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1609 g T

theorem ec73979_3284_1_1750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1627 g T

@[reducible] noncomputable def ec73979_3284_1_1751 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1612 g p

@[reducible] noncomputable def ec73979_3284_1_1752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1600 g p

@[reducible] noncomputable def ec73979_3284_1_1753 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1620 g p

theorem ec73979_3284_1_1754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1624 g p

theorem ec73979_3284_1_1755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1626 g p

@[reducible] noncomputable def ec73979_3284_1_1756 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1589 g p

@[reducible] noncomputable def ec73979_3284_1_1757 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1614 g p

@[reducible] noncomputable def ec73979_3284_1_1758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1622 g p

@[reducible] noncomputable def ec73979_3284_1_1759 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1615 g p

@[reducible] noncomputable def ec73979_3284_1_1760 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1592 g p

theorem ec73979_3284_1_1761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1594 g p

@[reducible] noncomputable def ec73979_3284_1_1762 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1607 g T

@[reducible] noncomputable def ec73979_3284_1_1763 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1608 g p

@[reducible] noncomputable def ec73979_3284_1_1764 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1596 g p

theorem ec73979_3284_1_1765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1597 g p

@[reducible] noncomputable def ec73979_3284_1_1766 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1590 g p

theorem ec73979_3284_1_1767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1595 g p

theorem ec73979_3284_1_1768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1604 g p

@[reducible] noncomputable def ec73979_3284_1_1769 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1631 g p

theorem ec73979_3284_1_1770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1617 g p

theorem ec73979_3284_1_1771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1633 g p

@[reducible] noncomputable def ec73979_3284_1_1772 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1655 g p hp

@[reducible] noncomputable def ec73979_3284_1_1773 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1659 g T p

theorem ec73979_3284_1_1774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1648 g p hp

@[reducible] noncomputable def ec73979_3284_1_1775 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1636 g p hp

theorem ec73979_3284_1_1776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1637 g p hp

theorem ec73979_3284_1_1777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1656 g T p

@[reducible] noncomputable def ec73979_3284_1_1778 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1639 g p hp

@[reducible] noncomputable def ec73979_3284_1_1779 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1643 g T p

@[reducible] noncomputable def ec73979_3284_1_1780 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1647 g T p

@[reducible] noncomputable def ec73979_3284_1_1781 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1646 g T p

@[reducible] noncomputable def ec73979_3284_1_1782 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1657 g T p

@[reducible] noncomputable def ec73979_3284_1_1783 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1666 g p hp

@[reducible] noncomputable def ec73979_3284_1_1784 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1688 g p hp

theorem ec73979_3284_1_1785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1680 g T p

@[reducible] noncomputable def ec73979_3284_1_1786 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1684 g T p

@[reducible] noncomputable def ec73979_3284_1_1787 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1669 g T p

@[reducible] noncomputable def ec73979_3284_1_1788 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1675 g T p

@[reducible] noncomputable def ec73979_3284_1_1789 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1685 g p hp

@[reducible] noncomputable def ec73979_3284_1_1790 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1677 g T p

@[reducible] noncomputable def ec73979_3284_1_1791 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1667 g T p

@[reducible] noncomputable def ec73979_3284_1_1792 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1638 g T p

@[reducible] noncomputable def ec73979_3284_1_1793 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1689 g T p

theorem ec73979_3284_1_1794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1674 g T p

@[reducible] noncomputable def ec73979_3284_1_1795 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1658 g p hp

theorem ec73979_3284_1_1796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1644 g T p

theorem ec73979_3284_1_1797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1642 g p hp

@[reducible] noncomputable def ec73979_3284_1_1798 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1673 g T p

@[reducible] noncomputable def ec73979_3284_1_1799 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1660 g T p

theorem ec73979_3284_1_1800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1665 g T p

@[reducible] noncomputable def ec73979_3284_1_1801 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1645 g T p

theorem ec73979_3284_1_1802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1664 g T p

@[reducible] noncomputable def ec73979_3284_1_1803 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1663 g p hp

@[reducible] noncomputable def ec73979_3284_1_1804 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1653 g T p

@[reducible] noncomputable def ec73979_3284_1_1805 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1687 g p hp

@[reducible] noncomputable def ec73979_3284_1_1806 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1654 g p hp

@[reducible] noncomputable def ec73979_3284_1_1807 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1650 g T p

@[reducible] noncomputable def ec73979_3284_1_1808 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1676 g T p

@[reducible] noncomputable def ec73979_3284_1_1809 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1652 g T p

@[reducible] noncomputable def ec73979_3284_1_1810 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1679 g T p

@[reducible] noncomputable def ec73979_3284_1_1811 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1686 g p hp

@[reducible] noncomputable def ec73979_3284_1_1812 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1683 g p hp

@[reducible] noncomputable def ec73979_3284_1_1813 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1682 g p hp

theorem ec73979_3284_1_1814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1690 g T p

@[reducible] noncomputable def ec73979_3284_1_1815 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1662 g T p

@[reducible] noncomputable def ec73979_3284_1_1816 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1672 g p hp

theorem ec73979_3284_1_1817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1651 g p hp

@[reducible] noncomputable def ec73979_3284_1_1818 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1693 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1819 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1695 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1820 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1694 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1821 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1691 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1822 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1696 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1823 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1692 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1824 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1698 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1825 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1702 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1826 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1700 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1827 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1697 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1828 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1701 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1829 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1699 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1830 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1703 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1831 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1704 g T p hp F U

theorem ec73979_3284_1_1832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1750 g T

@[reducible] noncomputable def ec73979_3284_1_1833 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1749 g T

theorem ec73979_3284_1_1834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1770 g p

@[reducible] noncomputable def ec73979_3284_1_1835 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1742 g p

@[reducible] noncomputable def ec73979_3284_1_1836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1766 g p

theorem ec73979_3284_1_1837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1754 g p

@[reducible] noncomputable def ec73979_3284_1_1838 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1746 g T

@[reducible] noncomputable def ec73979_3284_1_1839 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1745 g p

@[reducible] noncomputable def ec73979_3284_1_1840 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1757 g p

@[reducible] noncomputable def ec73979_3284_1_1841 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1735 g p

@[reducible] noncomputable def ec73979_3284_1_1842 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1762 g T

@[reducible] noncomputable def ec73979_3284_1_1843 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1753 g p

theorem ec73979_3284_1_1844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1736 g p

@[reducible] noncomputable def ec73979_3284_1_1845 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1741 g p

@[reducible] noncomputable def ec73979_3284_1_1846 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1806 g p hp

@[reducible] noncomputable def ec73979_3284_1_1847 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1804 g T p

@[reducible] noncomputable def ec73979_3284_1_1848 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1809 g T p

@[reducible] noncomputable def ec73979_3284_1_1849 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1812 g p hp

@[reducible] noncomputable def ec73979_3284_1_1850 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1808 g T p

@[reducible] noncomputable def ec73979_3284_1_1851 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1811 g p hp

@[reducible] noncomputable def ec73979_3284_1_1852 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1813 g p hp

@[reducible] noncomputable def ec73979_3284_1_1853 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1807 g T p

@[reducible] noncomputable def ec73979_3284_1_1854 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1775 g p hp

theorem ec73979_3284_1_1855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1800 g T p

@[reducible] noncomputable def ec73979_3284_1_1856 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1816 g p hp

@[reducible] noncomputable def ec73979_3284_1_1857 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1778 g p hp

theorem ec73979_3284_1_1858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1794 g T p

@[reducible] noncomputable def ec73979_3284_1_1859 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1805 g p hp

theorem ec73979_3284_1_1860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1785 g T p

@[reducible] noncomputable def ec73979_3284_1_1861 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1781 g T p

@[reducible] noncomputable def ec73979_3284_1_1862 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1784 g p hp

theorem ec73979_3284_1_1863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1797 g p hp

@[reducible] noncomputable def ec73979_3284_1_1864 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1780 g T p

@[reducible] noncomputable def ec73979_3284_1_1865 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1788 g T p

@[reducible] noncomputable def ec73979_3284_1_1866 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1772 g p hp

@[reducible] noncomputable def ec73979_3284_1_1867 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1822 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1868 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1827 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1869 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1831 g T p hp F U

@[reducible] noncomputable def ec73979_3284_1_1870 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) (i : ι) ↦ ec73979_3284_1_1828 g ι z p hp i

@[reducible] noncomputable def ec73979_3284_1_1871 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Nat → (p : Nat) → Fact (Nat.Prime p) → ι → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (T p : Nat) (hp : Fact (Nat.Prime p)) (i : ι) ↦ ec73979_3284_1_1803 g p hp (ec73979_3284_1_1870 g ι z p hp i) (ec73979_3284_1_1850 g T p)

@[reducible] noncomputable def ec73979_3284_1_1872 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1752 g p

@[reducible] noncomputable def ec73979_3284_1_1873 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1759 g p

theorem ec73979_3284_1_1874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1797 g p hp

@[reducible] noncomputable def ec73979_3284_1_1875 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1789 g p hp

@[reducible] noncomputable def ec73979_3284_1_1876 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1805 g p hp

@[reducible] noncomputable def ec73979_3284_1_1877 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1787 g T p

@[reducible] noncomputable def ec73979_3284_1_1878 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1819 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1879 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1825 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1880 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1826 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1881 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1829 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1882 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1827 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1883 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1824 g T p hp U

theorem ec73979_3284_1_1884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) → ∀ (T : Nat), @LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T → ∀ (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), (ec73979_3284_1_735 g p hp fun (U : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_758 g ι ec_h1 z p hp F U) → ec73979_3284_1_504 p (ec73979_3284_1_927 g ι ec_h0 z star T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (hstar : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)) (T : Nat) (hT : @LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (h : ec73979_3284_1_735 g p hp fun (U : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_758 g ι ec_h1 z p hp F U) ↦ @ec73979_3284_1_726 g p hp (ec73979_3284_1_930 g ι ec_h1 z p hp F) (fun (x : ec73979_3284_1_910 g p hp (ec73979_3284_1_930 g ι ec_h1 z p hp F)) ↦ ec73979_3284_1_504 p (ec73979_3284_1_927 g ι ec_h0 z star T p)) h fun (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) (h : ec73979_3284_1_928 g ι ec_h1 z p hp F U) ↦ @And.casesOn.{0} (ec73979_3284_1_993 g p hp (ec73979_3284_1_90 (ec73979_3284_1_90 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec73979_3284_1_122 ec73979_3284_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))
    (ec73979_3284_1_972 g p)) F) (ec73979_3284_1_922 g p hp F (And (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1022 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1048 g ι ec_h1 z z_1 → ec73979_3284_1_992 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1004 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)))))) (fun (x : ec73979_3284_1_928 g ι ec_h1 z p hp F U) ↦ ec73979_3284_1_504 p (ec73979_3284_1_1057 g ι ec_h0 z star T p)) h fun (hdF : ec73979_3284_1_993 g p hp (ec73979_3284_1_90 (ec73979_3284_1_90 (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec73979_3284_1_122 ec73979_3284_1_86 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec73979_3284_1_972 g p)) F) (right : ec73979_3284_1_922 g p hp F (And (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1022 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1048 g ι ec_h1 z z_1 → ec73979_3284_1_992 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1004 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)))))) ↦ @And.casesOn.{0} (ec73979_3284_1_1167 g p hp F) (And
    (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1177 g ι ec_h1 z z_1 → ec73979_3284_1_1148 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1126 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U))))) (fun (x : ec73979_3284_1_922 g p hp F (And (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1177 g ι ec_h1 z z_1 → ec73979_3284_1_1148 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1126 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)))))) ↦ ec73979_3284_1_504 p (ec73979_3284_1_1192 g ι ec_h0 z star T p)) right fun (heF : ec73979_3284_1_1167 g p hp F) (right : And (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1177 g ι ec_h1 z z_1 → ec73979_3284_1_1148 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1126 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U))))) ↦ @And.casesOn.{0} (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F
    (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1310 g ι ec_h1 z z_1 → ec73979_3284_1_1275 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1264 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)))) (fun (x : And (ec73979_3284_1_854 g p hp U) (And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1310 g ι ec_h1 z z_1 → ec73979_3284_1_1275 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1264 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U))))) ↦ ec73979_3284_1_504 p (ec73979_3284_1_1320 g ι ec_h0 z star T p)) right fun (hdU : ec73979_3284_1_854 g p hp U) (right : And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1310 g ι ec_h1 z z_1 → ec73979_3284_1_1275 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1264 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)))) ↦ @And.casesOn.{0} (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1435 g ι ec_h1 z z_1 → ec73979_3284_1_1378 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1380 g p hp
    (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U))) (fun (x : And (ec73979_3284_1_1167 g p hp U) (ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1435 g ι ec_h1 z z_1 → ec73979_3284_1_1378 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1380 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)))) ↦ ec73979_3284_1_504 p (ec73979_3284_1_1449 g ι ec_h0 z star T p)) right fun (heU : ec73979_3284_1_1167 g p hp U) (right : ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1435 g ι ec_h1 z z_1 → ec73979_3284_1_1378 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1380 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U))) ↦ @And.casesOn.{0} (ec73979_3284_1_495 p (ec73979_3284_1_770 g p hp F) (ec73979_3284_1_1466 p hp)) (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1562 g ι ec_h1 z z_1 → ec73979_3284_1_1559 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1531 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)) (fun (x : ec73979_3284_1_929 g p hp F (∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1562 g ι ec_h1 z z_1 → ec73979_3284_1_1559 g p hp
    (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1531 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U))) ↦ ec73979_3284_1_504 p (ec73979_3284_1_1579 g ι ec_h0 z star T p)) right fun (hFn : ec73979_3284_1_495 p (ec73979_3284_1_770 g p hp F) (ec73979_3284_1_1466 p hp)) (hjet : ∀ (z_1 : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int), ec73979_3284_1_1562 g ι ec_h1 z z_1 → ec73979_3284_1_1559 g p hp (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1531 g p hp (z_1 i)) (ec73979_3284_1_525 g p) F (ec73979_3284_1_872 g p hp U)) ↦ @Exists.intro.{0} (Fact (Nat.Prime p)) (ec73979_3284_1_1579 g ι ec_h0 z star T p) hp (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.certificate (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool ι p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nz g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g) T (ec73979_3284_1_24 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.fintype instDecidableEqBool ec_h0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) z Bool.false star (ec73979_3284_1_1641 g T p) (ec73979_3284_1_536 g T p) (@LT.lt.le.{0} Real Real.instPreorder ec73979_3284_1_84 (ec73979_3284_1_24 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rho_pos g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rho_small g) hT
    (@Eq.mpr.{0} (ec73979_3284_1_1668 g T p (ec73979_3284_1_1641 g T p)) (ec73979_3284_1_1668 g T p (ec73979_3284_1_1681 g T p)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1668 g T p (ec73979_3284_1_1641 g T p)) (ec73979_3284_1_1668 g T p (ec73979_3284_1_1681 g T p))) (@ec73979_3284_1_7 (ec73979_3284_1_120 (ec73979_3284_1_161 g (ec73979_3284_1_51 T)) (ec73979_3284_1_1585 g p)) (ec73979_3284_1_1681 g T p) (fun (_a : Real) ↦ ec73979_3284_1_1668 g T p _a) (ec73979_3284_1_37 (ec73979_3284_1_6 g) (ec73979_3284_1_51 T) (ec73979_3284_1_1585 g p)))) (@mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder (ec73979_3284_1_526 g T p) (ec73979_3284_1_242 g) (ec73979_3284_1_6 g) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec73979_3284_1_482 g) (@ec73979_3284_1_68 (ec73979_3284_1_51 T) (ec73979_3284_1_1585 g p) ec73979_3284_1_16 ec73979_3284_1_70 (ec73979_3284_1_193 T) (@pow_nonneg.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) ec73979_3284_1_16 (ec73979_3284_1_12 p) (@IsOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) ec73979_3284_1_70 (ec73979_3284_1_184 p) (ec73979_3284_1_183 g))))) (@Eq.le.{0} Real Real.instPreorder (ec73979_3284_1_120 (ec73979_3284_1_171 g (ec73979_3284_1_51 T)) (ec73979_3284_1_1585 g p)) (ec73979_3284_1_171 g (ec73979_3284_1_537 g T p)) (ec73979_3284_1_37 (ec73979_3284_1_24 g) (ec73979_3284_1_51 T) (ec73979_3284_1_1585 g p))) (ec73979_3284_1_1697 g T p hp U)
    (fun (hlow : @OAI.NumberTheory.ABC.Witt.Low.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1631 g p) (ec73979_3284_1_1678 g T p) (ec73979_3284_1_1709 g ι z star T p hp U)) ↦ @pow_ne_zero.{0} (ZMod p) (ec73979_3284_1_1713 p hp) (ec73979_3284_1_1731 g ι z star p hp U) (@isReduced_of_noZeroDivisors.{0} (ZMod p) (ec73979_3284_1_1713 p hp) (@IsDomain.to_noZeroDivisors.{0} (ZMod p) (ec73979_3284_1_1722 p hp) (@ZMod.instIsDomain p hp))) T (@Eq.mpr.{0} (ec73979_3284_1_495 p (ec73979_3284_1_1731 g ι z star p hp U) (ec73979_3284_1_1717 p hp)) (ec73979_3284_1_495 p (ec73979_3284_1_1730 g ι z star p hp F) (ec73979_3284_1_1717 p hp)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_495 p (ec73979_3284_1_1731 g ι z star p hp U) (ec73979_3284_1_1717 p hp)) (ec73979_3284_1_495 p (ec73979_3284_1_1730 g ι z star p hp F) (ec73979_3284_1_1717 p hp))) (@ec73979_3284_1_507 p (ec73979_3284_1_1731 g ι z star p hp U) (ec73979_3284_1_1730 g ι z star p hp F) (fun (_a : ZMod p) ↦ ec73979_3284_1_495 p _a (ec73979_3284_1_1717 p hp)) (@Eq.symm.{1} (ZMod p) (ec73979_3284_1_1730 g ι z star p hp F) (ec73979_3284_1_1731 g ι z star p hp U) (@OAI.NumberTheory.ABC.Witt.Jet.waeval.{0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod.commRing p) (ec73979_3284_1_1729 g ι z star p hp)
    (ec73979_3284_1_1620 g p) F (ec73979_3284_1_1728 g p hp U) (ec73979_3284_1_1712 g ι ec_h1 z p hp F U hjet star) (ec73979_3284_1_1599 g p))))) (@id.{0} (ec73979_3284_1_495 p (ec73979_3284_1_1730 g ι z star p hp F) (ec73979_3284_1_1717 p hp)) (@Eq.mpr.{0} (ec73979_3284_1_495 p (ec73979_3284_1_1721 g p (ec73979_3284_1_1715 g p fun (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1725 g p hp (z star t)) F) (ec73979_3284_1_1717 p hp)) (ec73979_3284_1_495 p (ec73979_3284_1_770 g p hp F) (ec73979_3284_1_1717 p hp)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_495 p (ec73979_3284_1_1721 g p (ec73979_3284_1_1715 g p fun (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1725 g p hp (z star t)) F) (ec73979_3284_1_1717 p hp)) (ec73979_3284_1_495 p (ec73979_3284_1_770 g p hp F) (ec73979_3284_1_1717 p hp))) (@congrArg.{1, 1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) Prop (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (fun (_a : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_495 p (ec73979_3284_1_1721 g p (ec73979_3284_1_1715 g p fun (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ ec73979_3284_1_1725 g p hp (_a t)) F) (ec73979_3284_1_1717 p hp)) hstar)) hFn))) (@Eq.mp.{0} (ec73979_3284_1_485 p (ec73979_3284_1_1732 g ι z star T p hp U) (ec73979_3284_1_1717 p hp)) (ec73979_3284_1_485 p (ec73979_3284_1_1734 g ι z star T p hp U)
    (ec73979_3284_1_1717 p hp)) (@ec73979_3284_1_507 p (ec73979_3284_1_1732 g ι z star T p hp U) (ec73979_3284_1_1734 g ι z star T p hp U) (ec73979_3284_1_1716 p hp) (@map_pow.{0, 0, 0} (@ec73979_3284_1_1618 g p (ec73979_3284_1_508 p)) (ZMod p) (@ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1718 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_1724 g p) (ec73979_3284_1_541 p)) (ec73979_3284_1_1723 g p) (ec73979_3284_1_614 g p) (ec73979_3284_1_965 p hp) (@MonoidWithZeroHomClass.toMonoidHomClass.{0, 0, 0} (@ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1718 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_1724 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_1618 g p (ec73979_3284_1_508 p)) (ZMod p) (@NonAssocSemiring.toMulZeroOneClass.{0} (@ec73979_3284_1_1618 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_1714 g p)) (@NonAssocSemiring.toMulZeroOneClass.{0} (ZMod p) (ec73979_3284_1_1719 p hp)) (ec73979_3284_1_1723 g p) (@RingHomClass.toMonoidWithZeroHomClass.{0, 0, 0} (@ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1718 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_1724 g p) (ec73979_3284_1_541 p)) (@ec73979_3284_1_1618 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_1714 g p) (ec73979_3284_1_1719 p hp) (ec73979_3284_1_1723 g p) (@AlgHomClass.toRingHomClass.{0, 0, 0, 0} (@ec73979_3284_1_580 g p (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1718 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_1724 g p) (ec73979_3284_1_541 p))
    (ZMod p) (@ec73979_3284_1_1618 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1718 g p) (ec73979_3284_1_1722 p hp) (ec73979_3284_1_1724 g p) (ec73979_3284_1_541 p) (ec73979_3284_1_1723 g p) (@AlgHom.algHomClass.{0, 0, 0} (ZMod p) (@ec73979_3284_1_1618 g p (ec73979_3284_1_508 p)) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1718 g p) (ec73979_3284_1_542 p) (ec73979_3284_1_1724 g p) (ec73979_3284_1_541 p))))) (ec73979_3284_1_769 g ι z star p hp) (ec73979_3284_1_1728 g p hp U) T)) (@Eq.mp.{0} (ec73979_3284_1_485 p (ec73979_3284_1_1733 g ι z star T p hp U) (ec73979_3284_1_1717 p hp)) (ec73979_3284_1_485 p (ec73979_3284_1_1732 g ι z star T p hp U) (ec73979_3284_1_1717 p hp)) (@ec73979_3284_1_507 p (ec73979_3284_1_1733 g ι z star T p hp U) (ec73979_3284_1_1732 g ι z star T p hp U) (ec73979_3284_1_1716 p hp) (@OAI.NumberTheory.ABC.Witt.constantCoeff_shift.{0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod.commRing p) hp (ec73979_3284_1_1729 g ι z star p hp) (ec73979_3284_1_1697 g T p hp U))) (@OAI.NumberTheory.ABC.Witt.Low.coeff_eq_zero.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_508 p) (ec73979_3284_1_1727 g T p) (ec73979_3284_1_1631 g p) (ec73979_3284_1_273 g) (ec73979_3284_1_1709 g ι z star T p hp U) hlow (@Eq.mpr.{0} (ec73979_3284_1_9
    (ec73979_3284_1_1720 g p (ec73979_3284_1_273 g)) (ec73979_3284_1_1727 g T p)) (ec73979_3284_1_9 ec73979_3284_1_84 (ec73979_3284_1_1727 g T p)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_9 (ec73979_3284_1_1720 g p (ec73979_3284_1_273 g)) (ec73979_3284_1_1727 g T p)) (ec73979_3284_1_9 ec73979_3284_1_84 (ec73979_3284_1_1727 g T p))) (@ec73979_3284_1_7 (ec73979_3284_1_1720 g p (@OfNat.ofNat.{0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) (nat_lit 0) (@Zero.toOfNat0.{0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) (ec73979_3284_1_145 g)))) ec73979_3284_1_84 (fun (_a : Real) ↦ ec73979_3284_1_9 _a (ec73979_3284_1_1727 g T p)) (@map_zero.{0, 0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (@AddMonoidHom.{0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93) (ec73979_3284_1_145 g) Real.instZero (ec73979_3284_1_321 g) (@AddMonoidHomClass.toZeroHomClass.{0, 0, 0} (@AddMonoidHom.{0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93) (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93
    (ec73979_3284_1_321 g) (@AddMonoidHom.instAddMonoidHomClass.{0, 0} (@ec73979_3284_1_115 g (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat Nat.instSemiring))) Real (ec73979_3284_1_262 g) ec73979_3284_1_93)) (ec73979_3284_1_607 g p)))) (@ec73979_3284_1_71 (ec73979_3284_1_24 g) (ec73979_3284_1_1661 g T p) ec73979_3284_1_16 ec73979_3284_1_57 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rho_pos g) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec73979_3284_1_16) (@ec73979_3284_1_4 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec73979_3284_1_76)))))) (@Nat.cast.{0} Real ec73979_3284_1_99 (ec73979_3284_1_1726 g T p))) (@LT.lt.{0} Nat instLTNat ec73979_3284_1_65 (ec73979_3284_1_1726 g T p)) (@Nat.cast_pos'.{0} Real ec73979_3284_1_76 Real.partialOrder ec73979_3284_1_69 Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec73979_3284_1_76 (@FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder ec73979_3284_1_64)) (ec73979_3284_1_1726 g T p)) (@mul_pos.{0} Nat Nat.instMulZeroClass T (ec73979_3284_1_1600 g p) (@PartialOrder.toPreorder.{0} Nat ec73979_3284_1_50) (@LinearOrderedCommMonoidWithZero.toPosMulStrictMono.{0} Nat Nat.instLinearOrderedCommMonoidWithZero) (@LT.lt.trans_le.{0} Nat Nat.instPreorder ec73979_3284_1_65 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)
    (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T (@Fintype.card_pos.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ne g)) hT) (@pow_pos.{0} Nat (@Semiring.toMonoidWithZero.{0} Nat Nat.instSemiring) ec73979_3284_1_50 p (@IsStrictOrderedRing.toPosMulStrictMono.{0} Nat Nat.instSemiring ec73979_3284_1_50 Nat.instIsStrictOrderedRing) (@IsStrictOrderedRing.toZeroLEOneClass.{0} Nat Nat.instSemiring ec73979_3284_1_50 Nat.instIsStrictOrderedRing) (@Nat.Prime.pos p (@Fact.out (Nat.Prime p) hp)) (ec73979_3284_1_183 g)))))))))) (@Eq.mpr.{0} (∀ (a : Bool), ec73979_3284_1_1671 g p hp fun (R : @ec73979_3284_1_1618 g p (ec73979_3284_1_1625 p hp)) ↦ And (ec73979_3284_1_1640 g p hp (ec73979_3284_1_90 (ec73979_3284_1_85 g a) (ec73979_3284_1_1661 g T p)) R) (And (ec73979_3284_1_1649 g p hp (ec73979_3284_1_133 g (ec73979_3284_1_1661 g T p)) R) (∀ (i : ι), ec73979_3284_1_1663 g p hp (ec73979_3284_1_1701 g ι z p hp i) (ec73979_3284_1_276 g (ec73979_3284_1_1661 g T p)) (ec73979_3284_1_1687 g p hp (ec73979_3284_1_1682 g p hp (ec73979_3284_1_1658 g p hp (ec73979_3284_1_82 g a)) (ec73979_3284_1_1653 g T p)) R) (ec73979_3284_1_1697 g T p hp U)))) (∀ (a : Bool), ec73979_3284_1_1671 g p hp fun (R : @ec73979_3284_1_1618 g p (ec73979_3284_1_1625 p hp)) ↦ And (ec73979_3284_1_1640 g p hp (ec73979_3284_1_90 (ec73979_3284_1_85 g a) (ec73979_3284_1_1673 g T p)) R)
    (And (ec73979_3284_1_1694 g T p hp R) (∀ (i : ι), ec73979_3284_1_1663 g p hp (ec73979_3284_1_1701 g ι z p hp i) (ec73979_3284_1_1676 g T p) (ec73979_3284_1_1687 g p hp (ec73979_3284_1_1682 g p hp (ec73979_3284_1_1658 g p hp (ec73979_3284_1_82 g a)) (ec73979_3284_1_1653 g T p)) R) (ec73979_3284_1_1697 g T p hp U)))) (@id.{0} (@Eq.{1} Prop (∀ (a : Bool), ec73979_3284_1_1671 g p hp fun (R : @ec73979_3284_1_1618 g p (ec73979_3284_1_1625 p hp)) ↦ And (ec73979_3284_1_1640 g p hp (ec73979_3284_1_90 (ec73979_3284_1_85 g a) (ec73979_3284_1_1661 g T p)) R) (And (ec73979_3284_1_1649 g p hp (ec73979_3284_1_133 g (ec73979_3284_1_1661 g T p)) R) (∀ (i : ι), ec73979_3284_1_1663 g p hp (ec73979_3284_1_1701 g ι z p hp i) (ec73979_3284_1_276 g (ec73979_3284_1_1661 g T p)) (ec73979_3284_1_1687 g p hp (ec73979_3284_1_1682 g p hp (ec73979_3284_1_1658 g p hp (ec73979_3284_1_82 g a)) (ec73979_3284_1_1653 g T p)) R) (ec73979_3284_1_1697 g T p hp U)))) (∀ (a : Bool), ec73979_3284_1_1671 g p hp fun (R : @ec73979_3284_1_1618 g p (ec73979_3284_1_1625 p hp)) ↦ And (ec73979_3284_1_1640 g p hp (ec73979_3284_1_90 (ec73979_3284_1_85 g a) (ec73979_3284_1_1673 g T p)) R) (And (ec73979_3284_1_1694 g T p hp R) (∀ (i : ι), ec73979_3284_1_1663 g p hp (ec73979_3284_1_1701 g ι z p hp i) (ec73979_3284_1_1676 g T p) (ec73979_3284_1_1687 g p hp (ec73979_3284_1_1682 g p hp (ec73979_3284_1_1658 g p hp (ec73979_3284_1_82 g a)) (ec73979_3284_1_1653 g T p)) R) (ec73979_3284_1_1697 g T p hp U))))) (@ec73979_3284_1_7 (ec73979_3284_1_151
    (ec73979_3284_1_1653 g T p)) (ec73979_3284_1_1673 g T p) (fun (_a : Real) ↦ ∀ (a : Bool), ec73979_3284_1_1671 g p hp fun (R : @ec73979_3284_1_1618 g p (ec73979_3284_1_1625 p hp)) ↦ And (ec73979_3284_1_1640 g p hp (ec73979_3284_1_90 (ec73979_3284_1_85 g a) _a) R) (And (ec73979_3284_1_1649 g p hp (ec73979_3284_1_133 g _a) R) (∀ (i : ι), ec73979_3284_1_1663 g p hp (ec73979_3284_1_1701 g ι z p hp i) (ec73979_3284_1_276 g _a) (ec73979_3284_1_1687 g p hp (ec73979_3284_1_1682 g p hp (ec73979_3284_1_1658 g p hp (ec73979_3284_1_82 g a)) (ec73979_3284_1_1653 g T p)) R) (ec73979_3284_1_1697 g T p hp U)))) (@Nat.cast_mul.{0} Real ec73979_3284_1_34 T (ec73979_3284_1_1600 g p)))) fun (a : Bool) ↦ @Bool.casesOn.{0} (fun (x : Bool) ↦ ec73979_3284_1_1671 g p hp fun (R : @ec73979_3284_1_1744 g p (ec73979_3284_1_1737 p hp)) ↦ And (ec73979_3284_1_1640 g p hp (ec73979_3284_1_90 (ec73979_3284_1_85 g x) (ec73979_3284_1_1798 g T p)) R) (And (ec73979_3284_1_1820 g T p hp R) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1805 g p hp (ec73979_3284_1_1813 g p hp (ec73979_3284_1_1795 g p hp (ec73979_3284_1_82 g x)) (ec73979_3284_1_1804 g T p)) R) (ec73979_3284_1_1827 g T p hp U)))) a (@ec73979_3284_1_1817 g p hp (fun (R : @ec73979_3284_1_1744 g p (ec73979_3284_1_1737 p hp)) ↦ And (ec73979_3284_1_1821 g T p hp R) (And (ec73979_3284_1_1820 g T p hp R) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p)
    (ec73979_3284_1_1823 g T p hp R) (ec73979_3284_1_1827 g T p hp U)))) (ec73979_3284_1_1831 g T p hp F U) (@And.intro (ec73979_3284_1_1821 g T p hp (ec73979_3284_1_1831 g T p hp F U)) (And (ec73979_3284_1_1820 g T p hp (ec73979_3284_1_1831 g T p hp F U)) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1823 g T p hp (ec73979_3284_1_1831 g T p hp F U)) (ec73979_3284_1_1827 g T p hp U))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.patch_degree g p (ec73979_3284_1_1752 g p) T F U hdF hdU) (@And.intro (ec73979_3284_1_1820 g T p hp (ec73979_3284_1_1831 g T p hp F U)) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1823 g T p hp (ec73979_3284_1_1831 g T p hp F U)) (ec73979_3284_1_1827 g T p hp U)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.patch_energy g p (ec73979_3284_1_1752 g p) T F U heF heU) fun (i : ι) ↦ @Eq.mpr.{0} (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1823 g T p hp (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1846 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1823 g T p hp (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U))
    (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1846 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U))) (@congrArg.{1, 1} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) Prop (ec73979_3284_1_104 g) (ec73979_3284_1_259 g) (fun (_a : @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) ↦ ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1795 g p hp _a) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (@rfl.{1} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (ec73979_3284_1_104 g)))) (@Eq.mpr.{0} (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1846 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1856 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1846 g p hp) (ec73979_3284_1_1847 g T p))
    (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1856 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U))) (@ec73979_3284_1_1863 g p hp (ec73979_3284_1_1846 g p hp) (ec73979_3284_1_1856 g p hp) (fun (_a : @ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) ↦ ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp _a (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (@map_one.{0, 0, 0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (@ec73979_3284_1_107 g (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_1854 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp)) (ec73979_3284_1_206 g) (ec73979_3284_1_754 g p hp) (ec73979_3284_1_1857 g p hp) (@MonoidHomClass.toOneHomClass.{0, 0, 0} (@ec73979_3284_1_107 g (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_1854 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp))
    (@MulOneClass.toMulOne.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@MulZeroOneClass.toMulOneClass.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (ec73979_3284_1_234 g))) (@ec73979_3284_1_730 g p hp (@ec73979_3284_1_728 g p hp (ec73979_3284_1_1866 g p hp))) (ec73979_3284_1_1857 g p hp) (@MonoidWithZeroHomClass.toMonoidHomClass.{0, 0, 0} (@ec73979_3284_1_107 g (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_1854 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_234 g) (ec73979_3284_1_1866 g p hp) (ec73979_3284_1_1857 g p hp) (@RingHomClass.toMonoidWithZeroHomClass.{0, 0, 0} (@ec73979_3284_1_107 g (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_1854 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_212 g) (ec73979_3284_1_746 g p hp) (ec73979_3284_1_1857 g p hp) (@AlgHomClass.toRingHomClass.{0, 0, 0, 0} (@ec73979_3284_1_107 g (@ec73979_3284_1_935 g p
    (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_1854 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp)) Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_747 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp) (ec73979_3284_1_1857 g p hp) (@AlgHom.algHomClass.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_1854 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_1862 g p hp)))))) (ec73979_3284_1_780 g p hp)))) (@Eq.mpr.{0} (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1856 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1851 g p hp) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1856 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i
    (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1851 g p hp) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U))) (@ec73979_3284_1_1863 g p hp (ec73979_3284_1_1852 g p hp (ec73979_3284_1_1851 g p hp) (ec73979_3284_1_1847 g T p)) (ec73979_3284_1_1851 g p hp) (fun (_a : @ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) ↦ ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp _a (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (@one_pow.{0} (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_1783 g p hp) (ec73979_3284_1_1847 g T p)))) (@Eq.mpr.{0} (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1851 g p hp) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1869 g T p hp F U) (ec73979_3284_1_1868 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1859 g p hp (ec73979_3284_1_1851 g p hp) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1868 g T p hp U)) (ec73979_3284_1_1871 g ι z T p hp i (ec73979_3284_1_1869 g T p hp F U) (ec73979_3284_1_1868 g T p hp U))) (@ec73979_3284_1_1863 g p hp (@ec73979_3284_1_771 g p hp (@ec73979_3284_1_727 g p hp (@ec73979_3284_1_722 g p hp (ec73979_3284_1_1849 g p hp))) (@ec73979_3284_1_740 g p hp (@ec73979_3284_1_734 g p hp (@ec73979_3284_1_732 g p hp (ec73979_3284_1_1849 g p hp)))) (ec73979_3284_1_1869 g T p hp F U)) (ec73979_3284_1_1869 g T p hp F U)
    (fun (_a : @ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) ↦ ec73979_3284_1_1871 g ι z T p hp i _a (ec73979_3284_1_1868 g T p hp U)) (@one_mul.{0} (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_774 g p hp) (ec73979_3284_1_1869 g T p hp F U)))) (@OAI.NumberTheory.ABC.Witt.Jet.mono.{0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod.commRing p) (ec73979_3284_1_1870 g ι z p hp i) (ec73979_3284_1_1853 g T p) (ec73979_3284_1_1850 g T p) (@OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.patchPower.{0} (@ec73979_3284_1_1744 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_677 g p) T (ec73979_3284_1_1842 g T) F (ec73979_3284_1_1867 g p hp U)) (ec73979_3284_1_1868 g T p hp U) (@OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.jet_patchPower.{0, 0} (ZMod p) (ZMod.commRing p) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) T p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) hp (ec73979_3284_1_1842 g T) (ec73979_3284_1_1843 g p) (@ec73979_3284_1_68 (ec73979_3284_1_250 g) (ec73979_3284_1_51 T) ec73979_3284_1_16 ec73979_3284_1_70 (@le_of_lt.{0} Real ec73979_3284_1_16 ec73979_3284_1_84 (ec73979_3284_1_250 g) (@ec73979_3284_1_71 ec73979_3284_1_205 (ec73979_3284_1_24 g) ec73979_3284_1_16 ec73979_3284_1_57 (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec73979_3284_1_205 (nat_lit 4) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec73979_3284_1_303
    (@Eq.refl.{1} Bool (ec73979_3284_1_81 (nat_lit 4)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rho_pos g))) (ec73979_3284_1_193 T)) (ec73979_3284_1_1599 g p) (ec73979_3284_1_1870 g ι z p hp i) F (ec73979_3284_1_1867 g p hp U) (ec73979_3284_1_1712 g ι ec_h1 z p hp F U hjet i)) (@ec73979_3284_1_39 (ec73979_3284_1_1850 g T p) (ec73979_3284_1_1853 g T p) (@id.{0} (@Eq.{1} Real (ec73979_3284_1_1850 g T p) (ec73979_3284_1_1853 g T p)) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec73979_3284_1_1850 g T p) (ec73979_3284_1_1853 g T p) (ec73979_3284_1_1865 g T p) (@ec73979_3284_1_1 (ec73979_3284_1_246 g) (ec73979_3284_1_373 g) (ec73979_3284_1_1798 g T p) (ec73979_3284_1_1848 g T p) (ec73979_3284_1_1865 g T p) (@ec73979_3284_1_1 ec73979_3284_1_214 ec73979_3284_1_281 (ec73979_3284_1_24 g) (ec73979_3284_1_371 g) (ec73979_3284_1_373 g) ec73979_3284_1_349 (ec73979_3284_1_443 g) (@ec73979_3284_1_35 ec73979_3284_1_169 ec73979_3284_1_166 (ec73979_3284_1_371 g) (ec73979_3284_1_373 g) ec73979_3284_1_166 (ec73979_3284_1_373 g) (@ec73979_3284_1_30 ec73979_3284_1_169 (ec73979_3284_1_324 g) ec73979_3284_1_166 (ec73979_3284_1_325 g) ec73979_3284_1_166 (ec73979_3284_1_373 g) (ec73979_3284_1_288 (ec73979_3284_1_24 g) ec73979_3284_1_165 ec73979_3284_1_406) (ec73979_3284_1_22 ec73979_3284_1_169) (ec73979_3284_1_379 g)) (ec73979_3284_1_378 g) (ec73979_3284_1_379 g))) (@ec73979_3284_1_196 T (ec73979_3284_1_388 T) (ec73979_3284_1_1845 g p) (ec73979_3284_1_1841 g p) (ec73979_3284_1_1848 g T p) (@ec73979_3284_1_351 T
    (ec73979_3284_1_160 T) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_444 T)) (@ec73979_3284_1_1834 g p (ec73979_3284_1_1845 g p) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_1837 g p)) (@ec73979_3284_1_35 (ec73979_3284_1_345 T) ec73979_3284_1_166 (ec73979_3284_1_1841 g p) (ec73979_3284_1_1848 g T p) ec73979_3284_1_166 (ec73979_3284_1_1848 g T p) (@ec73979_3284_1_30 (ec73979_3284_1_345 T) (ec73979_3284_1_1840 g p) ec73979_3284_1_166 (ec73979_3284_1_1861 g T p) ec73979_3284_1_166 (ec73979_3284_1_1848 g T p) (@ec73979_3284_1_188 (ec73979_3284_1_1840 g p) (ec73979_3284_1_1840 g p) (ec73979_3284_1_160 T) ec73979_3284_1_165 (ec73979_3284_1_290 (ec73979_3284_1_1845 g p) ec73979_3284_1_165 ec73979_3284_1_404)) (ec73979_3284_1_22 (ec73979_3284_1_345 T)) (ec73979_3284_1_1860 g T p)) (ec73979_3284_1_26 (ec73979_3284_1_1841 g p)) (ec73979_3284_1_1860 g T p))) (@ec73979_3284_1_35 (ec73979_3284_1_325 g) ec73979_3284_1_166 (ec73979_3284_1_1848 g T p) (ec73979_3284_1_1865 g T p) ec73979_3284_1_166 (ec73979_3284_1_1865 g T p) (@ec73979_3284_1_30 (ec73979_3284_1_325 g) (ec73979_3284_1_1861 g T p) ec73979_3284_1_166 (ec73979_3284_1_584 g T p) ec73979_3284_1_166 (ec73979_3284_1_1865 g T p) (@ec73979_3284_1_14 ec73979_3284_1_169 (ec73979_3284_1_1861 g T p) (ec73979_3284_1_575 g T p) (ec73979_3284_1_24 g) ec73979_3284_1_165 (@ec73979_3284_1_192 (ec73979_3284_1_1840 g p) (ec73979_3284_1_554 g p) (ec73979_3284_1_160 T) ec73979_3284_1_165 (ec73979_3284_1_288 (ec73979_3284_1_1845 g p) ec73979_3284_1_165 ec73979_3284_1_406)))
    (ec73979_3284_1_22 (ec73979_3284_1_325 g)) (ec73979_3284_1_1858 g T p)) (ec73979_3284_1_26 (ec73979_3284_1_1848 g T p)) (ec73979_3284_1_1858 g T p))) (@ec73979_3284_1_1 (ec73979_3284_1_1842 g T) (ec73979_3284_1_1833 g T) (ec73979_3284_1_1843 g p) (ec73979_3284_1_1839 g p) (ec73979_3284_1_1864 g T p) (@ec73979_3284_1_1 (ec73979_3284_1_250 g) (ec73979_3284_1_372 g) (ec73979_3284_1_51 T) (ec73979_3284_1_388 T) (ec73979_3284_1_1833 g T) (@ec73979_3284_1_1 ec73979_3284_1_205 (ec73979_3284_1_176 ec73979_3284_1_168 ec73979_3284_1_166) (ec73979_3284_1_24 g) (ec73979_3284_1_371 g) (ec73979_3284_1_372 g) (@ec73979_3284_1_11 ec73979_3284_1_205 (nat_lit 4) ec73979_3284_1_303) (ec73979_3284_1_443 g) (@ec73979_3284_1_35 ec73979_3284_1_168 ec73979_3284_1_166 (ec73979_3284_1_371 g) (ec73979_3284_1_372 g) ec73979_3284_1_166 (ec73979_3284_1_372 g) (@ec73979_3284_1_30 ec73979_3284_1_168 (ec73979_3284_1_324 g) ec73979_3284_1_166 (ec73979_3284_1_323 g) ec73979_3284_1_166 (ec73979_3284_1_372 g) (ec73979_3284_1_286 (ec73979_3284_1_24 g) ec73979_3284_1_165 ec73979_3284_1_405) (ec73979_3284_1_22 ec73979_3284_1_168) (ec73979_3284_1_380 g)) (ec73979_3284_1_378 g) (ec73979_3284_1_380 g))) (@ec73979_3284_1_351 T (ec73979_3284_1_51 T) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_444 T)) (@ec73979_3284_1_35 (ec73979_3284_1_323 g) ec73979_3284_1_166 (ec73979_3284_1_388 T) (ec73979_3284_1_1833 g T) ec73979_3284_1_166 (ec73979_3284_1_1833 g T) (@ec73979_3284_1_30 (ec73979_3284_1_323 g) (ec73979_3284_1_345 T) ec73979_3284_1_166
    (ec73979_3284_1_1838 g T) ec73979_3284_1_166 (ec73979_3284_1_1833 g T) (@ec73979_3284_1_197 (ec73979_3284_1_345 T) (ec73979_3284_1_346 T) (ec73979_3284_1_24 g) ec73979_3284_1_165 (ec73979_3284_1_286 (ec73979_3284_1_160 T) ec73979_3284_1_165 ec73979_3284_1_405)) (ec73979_3284_1_22 (ec73979_3284_1_323 g)) (ec73979_3284_1_1832 g T)) (ec73979_3284_1_26 (ec73979_3284_1_388 T)) (ec73979_3284_1_1832 g T))) (@Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec73979_3284_1_28 (ec73979_3284_1_1835 g p) (ec73979_3284_1_1841 g p) ec73979_3284_1_214 ec73979_3284_1_281 (ec73979_3284_1_1839 g p) (@ec73979_3284_1_1834 g p (ec73979_3284_1_1835 g p) ec73979_3284_1_165 ec73979_3284_1_182 (ec73979_3284_1_1837 g p)) ec73979_3284_1_349 (@Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec73979_3284_1_28 (ec73979_3284_1_1841 g p) ec73979_3284_1_281 ec73979_3284_1_265 (ec73979_3284_1_1839 g p) (@Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec73979_3284_1_28 ec73979_3284_1_169 ec73979_3284_1_126 (@ec73979_3284_1_131 ec73979_3284_1_245 ec73979_3284_1_343)) (@ec73979_3284_1_35 (ec73979_3284_1_1840 g p) ec73979_3284_1_166 ec73979_3284_1_265 (ec73979_3284_1_1839 g p) ec73979_3284_1_166 (ec73979_3284_1_1839 g p) (@ec73979_3284_1_30 (ec73979_3284_1_1840 g p) ec73979_3284_1_126 ec73979_3284_1_166 (ec73979_3284_1_1836 g p) ec73979_3284_1_166 (ec73979_3284_1_1839 g p) (@ec73979_3284_1_188 ec73979_3284_1_126 ec73979_3284_1_126 (ec73979_3284_1_1845 g p) ec73979_3284_1_165 (@ec73979_3284_1_131 ec73979_3284_1_266 ec73979_3284_1_418))
    (ec73979_3284_1_22 (ec73979_3284_1_1840 g p)) (ec73979_3284_1_1844 g p)) (ec73979_3284_1_26 ec73979_3284_1_265) (ec73979_3284_1_1844 g p)))) (@ec73979_3284_1_35 (ec73979_3284_1_1838 g T) ec73979_3284_1_166 (ec73979_3284_1_1839 g p) (ec73979_3284_1_1864 g T p) ec73979_3284_1_166 (ec73979_3284_1_1864 g T p) (@ec73979_3284_1_30 (ec73979_3284_1_1838 g T) (ec73979_3284_1_1836 g p) ec73979_3284_1_166 (ec73979_3284_1_588 g T p) ec73979_3284_1_166 (ec73979_3284_1_1864 g T p) (@ec73979_3284_1_14 (ec73979_3284_1_346 T) (ec73979_3284_1_1836 g p) (ec73979_3284_1_578 g T p) (ec73979_3284_1_24 g) ec73979_3284_1_165 (@ec73979_3284_1_197 (ec73979_3284_1_1836 g p) (ec73979_3284_1_556 g p) (ec73979_3284_1_160 T) ec73979_3284_1_165 (@ec73979_3284_1_195 ec73979_3284_1_126 ec73979_3284_1_159 (ec73979_3284_1_1845 g p) ec73979_3284_1_165 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec73979_3284_1_264 (nat_lit 2) ec73979_3284_1_121 (@Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec73979_3284_1_101 ec73979_3284_1_264 (nat_lit 2) (@ec73979_3284_1_222 ec73979_3284_1_168 ec73979_3284_1_126 (nat_lit 4) (nat_lit 1) (nat_lit 2) (nat_lit 1) (nat_lit 2) (nat_lit 1) (nat_lit 2) ec73979_3284_1_199 (@ec73979_3284_1_136 ec73979_3284_1_168 (nat_lit 4) ec73979_3284_1_170) (ec73979_3284_1_129 (@ec73979_3284_1_88 ec73979_3284_1_266 (nat_lit 1) (nat_lit 2) ec73979_3284_1_418)) (@Eq.refl.{1} Nat (Nat.mul (nat_lit 4) (nat_lit 1))) ec73979_3284_1_32)))))) (ec73979_3284_1_22 (ec73979_3284_1_1838 g T)) (ec73979_3284_1_1855 g T p))
    (ec73979_3284_1_26 (ec73979_3284_1_1839 g p)) (ec73979_3284_1_1855 g T p))))))))))))) (@ec73979_3284_1_1817 g p hp (fun (R : @ec73979_3284_1_1744 g p (ec73979_3284_1_1737 p hp)) ↦ And (ec73979_3284_1_1818 g T p hp R) (And (ec73979_3284_1_1820 g T p hp R) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1045 g T p hp R) (ec73979_3284_1_1827 g T p hp U)))) (ec73979_3284_1_1829 g T p hp U) (@And.intro (ec73979_3284_1_1818 g T p hp (ec73979_3284_1_1829 g T p hp U)) (And (ec73979_3284_1_1820 g T p hp (ec73979_3284_1_1829 g T p hp U)) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1826 g T p hp U) (ec73979_3284_1_1827 g T p hp U))) (@ec73979_3284_1_1774 g p hp (ec73979_3284_1_1790 g T p) (ec73979_3284_1_1786 g T p) (ec73979_3284_1_1769 g p) (ec73979_3284_1_1830 g T p hp U) (@ec73979_3284_1_1776 g p hp (ec73979_3284_1_1758 g p) (ec73979_3284_1_1769 g p) U hdU T) (@Eq.mpr.{0} (ec73979_3284_1_1801 g T p (ec73979_3284_1_1786 g T p)) (ec73979_3284_1_1801 g T p (ec73979_3284_1_1793 g T p)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1801 g T p (ec73979_3284_1_1786 g T p)) (ec73979_3284_1_1801 g T p (ec73979_3284_1_1793 g T p))) (@ec73979_3284_1_7 (ec73979_3284_1_98 g) (ec73979_3284_1_154 g) (fun (_a : Real) ↦ ec73979_3284_1_1801 g T p (ec73979_3284_1_90 _a (ec73979_3284_1_1798 g T p))) (@rfl.{1} Real (ec73979_3284_1_98 g)))) (@ec73979_3284_1_39 (ec73979_3284_1_1790 g T p)
    (ec73979_3284_1_1793 g T p) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec73979_3284_1_1790 g T p) (ec73979_3284_1_1793 g T p) (ec73979_3284_1_1792 g T p) (@ec73979_3284_1_386 T (ec73979_3284_1_1758 g p) (ec73979_3284_1_1739 g p) (ec73979_3284_1_1792 g T p) (ec73979_3284_1_445 T) (@ec73979_3284_1_402 g (ec73979_3284_1_1742 g p) (ec73979_3284_1_1751 g p) (ec73979_3284_1_1739 g p) (ec73979_3284_1_453 g) (ec73979_3284_1_1755 g p) (@ec73979_3284_1_396 g (ec73979_3284_1_1751 g p) (ec73979_3284_1_1739 g p) ec73979_3284_1_166 (ec73979_3284_1_1739 g p) (@ec73979_3284_1_393 g (ec73979_3284_1_1738 g p) ec73979_3284_1_166 (ec73979_3284_1_1764 g p) ec73979_3284_1_166 (ec73979_3284_1_1739 g p) (ec73979_3284_1_1761 g p) (ec73979_3284_1_394 g) (ec73979_3284_1_1771 g p)) (ec73979_3284_1_1748 g p) (ec73979_3284_1_1771 g p))) (@ec73979_3284_1_356 T (ec73979_3284_1_1739 g p) (ec73979_3284_1_1792 g T p) ec73979_3284_1_166 (ec73979_3284_1_1792 g T p) (@ec73979_3284_1_338 T (ec73979_3284_1_1764 g p) ec73979_3284_1_166 (ec73979_3284_1_1791 g T p) ec73979_3284_1_166 (ec73979_3284_1_1792 g T p) (@ec73979_3284_1_188 (ec73979_3284_1_1764 g p) (ec73979_3284_1_1764 g p) (ec73979_3284_1_51 T) ec73979_3284_1_165 (@ec73979_3284_1_194 (ec73979_3284_1_1760 g p) (ec73979_3284_1_1760 g p) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165 (ec73979_3284_1_1765 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_3284_1_165 (ec73979_3284_1_1768 g p)))) (ec73979_3284_1_339 T)
    (ec73979_3284_1_1796 g T p)) (ec73979_3284_1_26 (ec73979_3284_1_1739 g p)) (ec73979_3284_1_1796 g T p))) (@ec73979_3284_1_402 g (ec73979_3284_1_1798 g T p) (ec73979_3284_1_1799 g T p) (ec73979_3284_1_1792 g T p) (ec73979_3284_1_453 g) (ec73979_3284_1_1814 g T p) (@ec73979_3284_1_396 g (ec73979_3284_1_1799 g T p) (ec73979_3284_1_1792 g T p) ec73979_3284_1_166 (ec73979_3284_1_1792 g T p) (@ec73979_3284_1_393 g (ec73979_3284_1_1782 g T p) ec73979_3284_1_166 (ec73979_3284_1_1791 g T p) ec73979_3284_1_166 (ec73979_3284_1_1792 g T p) (@ec73979_3284_1_19 (ec73979_3284_1_392 g) (ec73979_3284_1_1738 g p) (ec73979_3284_1_1764 g p) (ec73979_3284_1_51 T) ec73979_3284_1_165 (ec73979_3284_1_1761 g p)) (ec73979_3284_1_394 g) (ec73979_3284_1_1796 g T p)) (ec73979_3284_1_1802 g T p) (ec73979_3284_1_1796 g T p))))))) (@And.intro (ec73979_3284_1_1820 g T p hp (ec73979_3284_1_1829 g T p hp U)) (∀ (i : ι), ec73979_3284_1_1803 g p hp (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1826 g T p hp U) (ec73979_3284_1_1827 g T p hp U)) (@ec73979_3284_1_1774 g p hp (ec73979_3284_1_1810 g T p) (ec73979_3284_1_1815 g T p) (ec73979_3284_1_1743 g p) (ec73979_3284_1_1830 g T p hp U) (@ec73979_3284_1_1776 g p hp (ec73979_3284_1_1756 g p) (ec73979_3284_1_1743 g p) U heU T) (@ec73979_3284_1_39 (ec73979_3284_1_1810 g T p) (ec73979_3284_1_1815 g T p) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec73979_3284_1_1810 g T p) (ec73979_3284_1_1815 g T p) (ec73979_3284_1_1773 g T p) (@ec73979_3284_1_386 T
    (ec73979_3284_1_1756 g p) (ec73979_3284_1_1763 g p) (ec73979_3284_1_1773 g T p) (ec73979_3284_1_445 T) (@ec73979_3284_1_382 g (ec73979_3284_1_1742 g p) (ec73979_3284_1_1751 g p) (ec73979_3284_1_1763 g p) (ec73979_3284_1_442 g) (ec73979_3284_1_1755 g p) (@ec73979_3284_1_354 g (ec73979_3284_1_1751 g p) (ec73979_3284_1_1763 g p) ec73979_3284_1_166 (ec73979_3284_1_1763 g p) (@ec73979_3284_1_330 g (ec73979_3284_1_1738 g p) ec73979_3284_1_166 (ec73979_3284_1_1740 g p) ec73979_3284_1_166 (ec73979_3284_1_1763 g p) (ec73979_3284_1_1767 g p) (ec73979_3284_1_329 g) (ec73979_3284_1_1747 g p)) (ec73979_3284_1_1748 g p) (ec73979_3284_1_1747 g p))) (@ec73979_3284_1_356 T (ec73979_3284_1_1763 g p) (ec73979_3284_1_1773 g T p) ec73979_3284_1_166 (ec73979_3284_1_1773 g T p) (@ec73979_3284_1_338 T (ec73979_3284_1_1740 g p) ec73979_3284_1_166 (ec73979_3284_1_1779 g T p) ec73979_3284_1_166 (ec73979_3284_1_1773 g T p) (@ec73979_3284_1_188 (ec73979_3284_1_1740 g p) (ec73979_3284_1_1740 g p) (ec73979_3284_1_51 T) ec73979_3284_1_165 (ec73979_3284_1_1765 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165 (ec73979_3284_1_1768 g p))) (ec73979_3284_1_339 T) (ec73979_3284_1_1777 g T p)) (ec73979_3284_1_26 (ec73979_3284_1_1763 g p)) (ec73979_3284_1_1777 g T p))) (@ec73979_3284_1_382 g (ec73979_3284_1_1798 g T p) (ec73979_3284_1_1799 g T p) (ec73979_3284_1_1773 g T p) (ec73979_3284_1_442 g) (ec73979_3284_1_1814 g T p) (@ec73979_3284_1_354 g (ec73979_3284_1_1799 g T p) (ec73979_3284_1_1773 g T p) ec73979_3284_1_166
    (ec73979_3284_1_1773 g T p) (@ec73979_3284_1_330 g (ec73979_3284_1_1782 g T p) ec73979_3284_1_166 (ec73979_3284_1_1779 g T p) ec73979_3284_1_166 (ec73979_3284_1_1773 g T p) (@ec73979_3284_1_19 (ec73979_3284_1_320 g) (ec73979_3284_1_1738 g p) (ec73979_3284_1_1740 g p) (ec73979_3284_1_51 T) ec73979_3284_1_165 (ec73979_3284_1_1767 g p)) (ec73979_3284_1_329 g) (ec73979_3284_1_1777 g T p)) (ec73979_3284_1_1802 g T p) (ec73979_3284_1_1777 g T p)))))) fun (i : ι) ↦ @OAI.NumberTheory.ABC.Witt.Jet.of_eq.{0, 0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ZMod p) (ZMod.commRing p) (ec73979_3284_1_1828 g ι z p hp i) (ec73979_3284_1_1808 g T p) (ec73979_3284_1_1880 g T p hp U) (ec73979_3284_1_1882 g T p hp U) (@Eq.mpr.{0} (ec73979_3284_1_1873 g p (ec73979_3284_1_1880 g T p hp U) (ec73979_3284_1_1882 g T p hp U)) (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1875 g p hp (ec73979_3284_1_1877 g T p)) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1873 g p (ec73979_3284_1_1880 g T p hp U) (ec73979_3284_1_1882 g T p hp U)) (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1875 g p hp (ec73979_3284_1_1877 g T p)) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U))) (@congrArg.{1, 1} Nat Prop (ec73979_3284_1_190 T (ec73979_3284_1_1872 g p)) (ec73979_3284_1_1877 g T p) (fun (_a : Nat) ↦ ec73979_3284_1_1873 g p
    (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1875 g p hp _a) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (@mul_comm.{0} Nat ec73979_3284_1_94 T (ec73979_3284_1_1872 g p)))) (@Eq.mpr.{0} (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1875 g p hp (ec73979_3284_1_1877 g T p)) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1878 g T p hp) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1875 g p hp (ec73979_3284_1_1877 g T p)) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1878 g T p hp) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U))) (@ec73979_3284_1_1874 g p hp (ec73979_3284_1_1875 g p hp (ec73979_3284_1_103 (ec73979_3284_1_1872 g p) T)) (ec73979_3284_1_1878 g T p hp) (fun (_a : @ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) ↦ ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp _a (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (@pow_mul.{0} (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_1783 g p hp) (ec73979_3284_1_788 g p hp) (ec73979_3284_1_1872 g p) T))) (@Eq.mpr.{0} (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1878 g T p hp) (ec73979_3284_1_1881 g T p hp U))
    (ec73979_3284_1_1882 g T p hp U)) (ec73979_3284_1_1873 g p (ec73979_3284_1_1883 g T p hp U) (ec73979_3284_1_1882 g T p hp U)) (@id.{0} (@Eq.{1} Prop (ec73979_3284_1_1873 g p (ec73979_3284_1_1876 g p hp (ec73979_3284_1_1878 g T p hp) (ec73979_3284_1_1881 g T p hp U)) (ec73979_3284_1_1882 g T p hp U)) (ec73979_3284_1_1873 g p (ec73979_3284_1_1883 g T p hp U) (ec73979_3284_1_1882 g T p hp U))) (@ec73979_3284_1_1874 g p hp (ec73979_3284_1_1879 g T p hp U) (ec73979_3284_1_1883 g T p hp U) (fun (_a : @ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) ↦ ec73979_3284_1_1873 g p _a (ec73979_3284_1_1882 g T p hp U)) (@Eq.symm.{1} (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_1883 g T p hp U) (ec73979_3284_1_1879 g T p hp U) (@mul_pow.{0} (@ec73979_3284_1_935 g p (ec73979_3284_1_1737 p hp)) (ec73979_3284_1_744 g p hp) (ec73979_3284_1_990 g p hp) U T)))) (@Eq.refl.{1} (@ec73979_3284_1_1744 g p (ec73979_3284_1_508 p)) (ec73979_3284_1_1883 g T p hp U))))))))))

theorem ec73979_3284_1_1885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) → ∀ (T : Nat), @LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T → ∀ (p : Nat) (hp : Fact (Nat.Prime p)), (@Exists.{1} (@ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) fun (F : @ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) ↦ @Exists.{1} (@ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) fun (U : @ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) ↦ @ec73979_3284_1_513 g p hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_509 g ι ec_h1 z) F U) → ec73979_3284_1_504 p (ec73979_3284_1_719 g ι ec_h0 z star T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (hstar : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)) (T : Nat) (hT : @LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T) (p : Nat) (hp : Fact (Nat.Prime p)) (h : @Exists.{1} (@ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) fun (F : @ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) ↦ @Exists.{1} (@ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) fun (U : @ec73979_3284_1_506 g p (@ec73979_3284_1_499 p (@ec73979_3284_1_483 p (@ZMod.instField p hp)))) ↦ @ec73979_3284_1_513 g p hp (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_509 g ι ec_h1 z) F U) ↦ @ec73979_3284_1_726 g p hp (ec73979_3284_1_778 g ι ec_h1 z p hp) (fun (x : ec73979_3284_1_735 g p hp (ec73979_3284_1_778 g ι ec_h1 z p hp)) ↦ ec73979_3284_1_504 p (ec73979_3284_1_719 g ι ec_h0 z star T p)) h (ec73979_3284_1_1884 g ι ec_h0 ec_h1 z star hstar T hT p hp)

theorem ec73979_3284_1_1886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι), @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) → ∀ (T : Nat), @LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T → ∀ (p : Nat), (@Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (F : @ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @Exists.{1} (@ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (U : @ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @ec73979_3284_1_58 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nz g) x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_243 g ι ec_h1 z) F U) → ec73979_3284_1_504 p (ec73979_3284_1_624 g ι ec_h0 z star T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (hstar : @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z star) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g)) (T : Nat) (hT : @LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g)) T) (p : Nat) (a : @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (F : @ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @Exists.{1} (@ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (U : @ec73979_3284_1_61 g (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @ec73979_3284_1_58 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nz g) x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_243 g ι ec_h1 z) F U) ↦ @Exists.casesOn.{0} (Fact (Nat.Prime p)) (ec73979_3284_1_621 g ι ec_h1 z p) (fun (x : ec73979_3284_1_504 p (ec73979_3284_1_621 g ι ec_h1 z p)) ↦ ec73979_3284_1_504 p (ec73979_3284_1_624 g ι ec_h0 z star T p)) a (ec73979_3284_1_1885 g ι ec_h0 ec_h1 z star hstar T hT p)

@[reducible] noncomputable def ec73979_3284_1_1889 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (p : Nat) → [CommSemiring.{0} (ZMod p)] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ @ec73979_3284_1_61 g (ZMod p)

@[reducible] noncomputable def ec73979_3284_1_1890 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (x : Fact (Nat.Prime p)) → (@ec73979_3284_1_1889 g p (@ec73979_3284_1_1887 p (@ec73979_3284_1_1888 p (@ZMod.instField p x))) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@ec73979_3284_1_1889 g p (@ec73979_3284_1_1887 p (@ec73979_3284_1_1888 p (@ZMod.instField p x))))

@[reducible] noncomputable def ec73979_3284_1_1891 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_162 (ec73979_3284_1_12 p) (ec73979_3284_1_183 g)

@[reducible] noncomputable def ec73979_3284_1_1893 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1891 g p

@[reducible] noncomputable def ec73979_3284_1_1895 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_310 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1896 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (x : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (a : ι) ↦ And (ec73979_3284_1_1894 ι ec_h1 a) (ec73979_3284_1_52 g (z a) x)

@[reducible] noncomputable def ec73979_3284_1_1897 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1895 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1898 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1897 g ι ec_h1 z

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Full deep-column certificate at the prescribed radius, for any sufficiently
large `T` and arbitrarily large Witt primes `p`. -/
theorem full_certificate [DecidableEq g.σ] [Fintype ι] (z : ι → g.σ → ℤ)
    (star : ι) (hz : ∀ i, g.label (z i)) (hstar : z star = g.z₀)
    (T : ℕ) (hT : Fintype.card g.σ ≤ T) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      OAI.NumberTheory.ABC.HasCert (fun i t ↦ (z i t : W p g.s (ZMod p)))
        (fun i a ↦ (g.full T (z i) a).map Int.cast)
        false star
        (g.scale.Cstar * T * (p : ℝ) ^ (g.s - 1))
        (g.scale.rho * T * (p : ℝ) ^ (g.s - 1)) := by
  exact (by rename_i ec_h0 ec_h1; exact (@Filter.Frequently.mono Nat (fun (p : Nat) ↦ @Exists (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1890 g p x fun (F : @ec73979_3284_1_1889 g p (@ec73979_3284_1_1887 p (@ec73979_3284_1_1888 p (@ZMod.instField p x)))) ↦ ec73979_3284_1_1890 g p x fun (U : @ec73979_3284_1_1889 g p (@ec73979_3284_1_1887 p (@ec73979_3284_1_1888 p (@ZMod.instField p x)))) ↦ @ec73979_3284_1_58 g p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nz g) x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.m₀ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) (ec73979_3284_1_243 g ι ec_h1 z) F U) (fun (p : Nat) ↦ @Exists (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_142 g ι T (ZMod p) (ec73979_3284_1_1892 p x) p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) x (ec73979_3284_1_285 g T) (ec73979_3284_1_189 g ec_h0 T) (fun (i : ι) (t : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) ↦ @Int.cast (OAI.NumberTheory.ABC.Witt.W p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) (@AddGroupWithOne.toIntCast (OAI.NumberTheory.ABC.Witt.W p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) (@Ring.toAddGroupWithOne (OAI.NumberTheory.ABC.Witt.W p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) (@CommRing.toRing (OAI.NumberTheory.ABC.Witt.W p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) (@OAI.NumberTheory.ABC.Witt.W.instCommRing p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) x (ZMod.commRing p))))) (z i t)) (fun (i : ι) (a : Bool) ↦ @ec73979_3284_1_112 g T (ZMod p) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.full g T (z i) a) (@Int.cast (ZMod p) (@AddGroupWithOne.toIntCast (ZMod p) (@Ring.toAddGroupWithOne (ZMod p) (@DivisionRing.toRing (ZMod p) (@Field.toDivisionRing (ZMod p) (ec73979_3284_1_1892 p x))))))) Bool.false star (ec73979_3284_1_220 g T (ec73979_3284_1_1893 g p)) (ec73979_3284_1_219 g T (ec73979_3284_1_1893 g p))) (@Filter.atTop Nat Nat.instPreorder) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.agree g (ec73979_3284_1_243 g ι ec_h1 z) fun (x : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (hx : ec73979_3284_1_310 g ι ec_h1 z x) ↦ @Exists.casesOn ι (ec73979_3284_1_1896 g ι ec_h1 z x) (fun (x_1 : @Exists ι (ec73979_3284_1_1896 g ι ec_h1 z x)) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g x) (@Iff.mp (ec73979_3284_1_1895 g ι ec_h1 z x) (@Exists ι (ec73979_3284_1_1896 g ι ec_h1 z x)) (@ec73979_3284_1_244 g ι ec_h1 z x) hx) fun (i : ι) (h : And (ec73979_3284_1_1894 ι ec_h1 i) (ec73979_3284_1_52 g (z i) x)) ↦ @And.casesOn (ec73979_3284_1_1894 ι ec_h1 i) (ec73979_3284_1_52 g (z i) x) (fun (x_1 : And (ec73979_3284_1_1894 ι ec_h1 i) (ec73979_3284_1_52 g (z i) x)) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g x) h fun (left : ec73979_3284_1_1894 ι ec_h1 i) (right : ec73979_3284_1_52 g (z i) x) ↦ @Eq.ndrec (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (z i) (fun (x : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1898 g ι ec_h1 z x → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.label g x) (fun (hx : ec73979_3284_1_1898 g ι ec_h1 z (z i)) ↦ hz i) x right hx) (ec73979_3284_1_1886 g ι ec_h0 ec_h1 z star hstar T hT)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_5651_1_1115 :
    Nat :=
  Nat.add ec24948_5651_1_1057 ec24948_5651_1_1029

theorem ec24948_5651_1_1146 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) ec24948_5651_1_205 (ec24948_5651_1_1003 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1041 g T ec24948_5651_1_205 (ec24948_5651_1_809 g T) (ec24948_5651_1_1003 g T) (ec24948_5651_1_1043 g T)

theorem ec24948_5651_1_1151 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)

theorem ec24948_5651_1_1162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_247 (ec24948_5651_1_1022 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1066 g T ec24948_5651_1_247 (ec24948_5651_1_809 g T) (ec24948_5651_1_1022 g T) (ec24948_5651_1_1059 g T)

theorem ec24948_5651_1_1164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_568 g) ec24948_5651_1_227) (ec24948_5651_1_701 T)) (ec24948_5651_1_814 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_59 (ec24948_5651_1_568 g) ec24948_5651_1_227 (ec24948_5651_1_701 T) (ec24948_5651_1_814 g T) ec24948_5651_1_227 (ec24948_5651_1_814 g T) (@ec24948_5651_1_45 (ec24948_5651_1_568 g) (ec24948_5651_1_581 T) ec24948_5651_1_227 (ec24948_5651_1_767 g T) ec24948_5651_1_227 (ec24948_5651_1_814 g T) (@ec24948_5651_1_275 (ec24948_5651_1_581 T) (ec24948_5651_1_579 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (ec24948_5651_1_480 (ec24948_5651_1_89 T) ec24948_5651_1_226 ec24948_5651_1_834)) (ec24948_5651_1_34 (ec24948_5651_1_568 g)) (ec24948_5651_1_820 g T)) (ec24948_5651_1_718 T) (ec24948_5651_1_820 g T)

theorem ec24948_5651_1_1166 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_460 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539 (Nat.add ec24948_5651_1_228 ec24948_5651_1_332) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_460 (nat_lit 0) (ec24948_5651_1_126 ec24948_5651_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec24948_5651_1_597) (ec24948_5651_1_599 ec24948_5651_1_30 ec24948_5651_1_460 ec24948_5651_1_212 ec24948_5651_1_591) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_5651_1_597 ec24948_5651_1_228 ec24948_5651_1_332 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_5651_1_597 ec24948_5651_1_177 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_5651_1_597 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_131 (nat_lit 0) ec24948_5651_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec24948_5651_1_597) (ec24948_5651_1_595 (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec24948_5651_1_903) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_5651_1_597 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_5651_1_131) ec24948_5651_1_460 ec24948_5651_1_188 ec24948_5651_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_5651_1_597 ec24948_5651_1_131 ec24948_5651_1_162 (nat_lit 10000000000) (ec24948_5651_1_599 (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec24948_5651_1_903)) (ec24948_5651_1_595 ec24948_5651_1_30 ec24948_5651_1_460 ec24948_5651_1_212 ec24948_5651_1_591) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24948_5651_1_460 ec24948_5651_1_131 Bool.false (nat_lit 10000000000) (nat_lit 0) ec24948_5651_1_427)))

theorem ec24948_5651_1_1169 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_460 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_1166 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

@[reducible] noncomputable def ec24948_5651_1_1170 :
    Nat :=
  Nat.add ec24948_5651_1_1101 ec24948_5651_1_1115

theorem ec24948_5651_1_1172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_52 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_317 g) (ec24948_5651_1_52 g) ((ec24948_5651_1_244 g).1 (ec24948_5651_1_1169 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24948_5651_1_52 g) (ec24948_5651_1_317 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))

theorem ec24948_5651_1_1173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec24948_5651_1_52 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_5651_1_97 g).2.1 (ec24948_5651_1_1172 g)

theorem ec24948_5651_1_1178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_767 g T) ec24948_5651_1_227) (ec24948_5651_1_692 g)) (ec24948_5651_1_901 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_59 (ec24948_5651_1_767 g T) ec24948_5651_1_227 (ec24948_5651_1_692 g) (ec24948_5651_1_901 g T) ec24948_5651_1_227 (ec24948_5651_1_901 g T) (@ec24948_5651_1_45 (ec24948_5651_1_767 g T) (ec24948_5651_1_560 g) ec24948_5651_1_227 (ec24948_5651_1_855 g T) ec24948_5651_1_227 (ec24948_5651_1_901 g T) (@ec24948_5651_1_22 (ec24948_5651_1_579 T) (ec24948_5651_1_560 g) (ec24948_5651_1_770 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (@ec24948_5651_1_275 (ec24948_5651_1_560 g) (ec24948_5651_1_569 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (ec24948_5651_1_480 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 ec24948_5651_1_834))) (ec24948_5651_1_34 (ec24948_5651_1_767 g T)) (ec24948_5651_1_910 g T)) (ec24948_5651_1_702 g) (ec24948_5651_1_910 g T)

theorem ec24948_5651_1_1179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) ec24948_5651_1_192 (ec24948_5651_1_983 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1041 g T ec24948_5651_1_192 (ec24948_5651_1_548 g T) (ec24948_5651_1_983 g T) (ec24948_5651_1_1146 g T)

theorem ec24948_5651_1_1181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_208 (ec24948_5651_1_996 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1066 g T ec24948_5651_1_208 (ec24948_5651_1_548 g T) (ec24948_5651_1_996 g T) (ec24948_5651_1_1162 g T)

theorem ec24948_5651_1_1183 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_306 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g) (Nat.add ec24948_5651_1_266 ec24948_5651_1_328) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_306 g) (nat_lit 0) (ec24948_5651_1_130 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_5651_1_461 g)) (ec24948_5651_1_459 g (nat_lit 1) (ec24948_5651_1_306 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec24948_5651_1_761 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_461 g) ec24948_5651_1_266 ec24948_5651_1_328 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_461 g) ec24948_5651_1_225 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_461 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (nat_lit 0) ec24948_5651_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_461 g)) (ec24948_5651_1_458 g ec24948_5651_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5651_1_363 g) (ec24948_5651_1_462 g)) (ec24948_5651_1_1169 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_461 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec24948_5651_1_306 g) ec24948_5651_1_216 ec24948_5651_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_461 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_5651_1_184 (nat_lit 4) (ec24948_5651_1_459 g ec24948_5651_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5651_1_363 g) (ec24948_5651_1_462 g))) (ec24948_5651_1_458 g (nat_lit 1) (ec24948_5651_1_306 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec24948_5651_1_761 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 0) (ec24948_5651_1_293 g))))

theorem ec24948_5651_1_1184 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_5651_1_349 g).1 (ec24948_5651_1_1183 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g)

theorem ec24948_5651_1_1189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_681 g T) (ec24948_5651_1_563 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_259 g T (ec24948_5651_1_586 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_5651_1_446 g)) (ec24948_5651_1_681 g T) (ec24948_5651_1_563 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec24948_5651_1_346 g T (ec24948_5651_1_586 g)) (ec24948_5651_1_681 g T) (ec24948_5651_1_737 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_254 g T) (ec24948_5651_1_586 g) (ec24948_5651_1_404 g T) (ec24948_5651_1_654 g) (ec24948_5651_1_737 g T) (ec24948_5651_1_115 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_301 T) (ec24948_5651_1_273 g) (ec24948_5651_1_404 g T) (ec24948_5651_1_109 T) (ec24948_5651_1_51 g) (ec24948_5651_1_213 T (ec24948_5651_1_273 g) (ec24948_5651_1_273 g) (ec24948_5651_1_290 g))) (ec24948_5651_1_598 g) (ec24948_5651_1_118 T (ec24948_5651_1_273 g) (ec24948_5651_1_654 g) (ec24948_5651_1_688 g) (ec24948_5651_1_181 g (ec24948_5651_1_654 g) (ec24948_5651_1_654 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec24948_5651_1_654 g))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_642 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_700 g T) (ec24948_5651_1_273 g) (ec24948_5651_1_737 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec24948_5651_1_586 g) (ec24948_5651_1_89 T) (ec24948_5651_1_654 g) (ec24948_5651_1_301 T) (ec24948_5651_1_700 g T) (ec24948_5651_1_598 g) (ec24948_5651_1_109 T) (ec24948_5651_1_99 T (ec24948_5651_1_654 g) ec24948_5651_1_131 (ec24948_5651_1_654 g) (ec24948_5651_1_661 g))) (ec24948_5651_1_51 g) (ec24948_5651_1_118 T (ec24948_5651_1_654 g) (ec24948_5651_1_273 g) (ec24948_5651_1_688 g) (ec24948_5651_1_15 g (ec24948_5651_1_654 g) ec24948_5651_1_131 (ec24948_5651_1_654 g) (ec24948_5651_1_661 g))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec24948_5651_1_254 g T) (nat_lit 2) (ec24948_5651_1_446 g) (ec24948_5651_1_548 g T) (ec24948_5651_1_550 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_586 g) (ec24948_5651_1_441 g) Bool.false (nat_lit 2) (nat_lit 0) (ec24948_5651_1_341 (ec24948_5651_1_441 g) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))

theorem ec24948_5651_1_1190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) ec24948_5651_1_163 (ec24948_5651_1_908 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1041 g T ec24948_5651_1_163 (ec24948_5651_1_681 g T) (ec24948_5651_1_908 g T) (ec24948_5651_1_1179 g T)

theorem ec24948_5651_1_1192 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_196 (ec24948_5651_1_951 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1066 g T ec24948_5651_1_196 (ec24948_5651_1_681 g T) (ec24948_5651_1_951 g T) (ec24948_5651_1_1181 g T)

@[reducible] noncomputable def ec24948_5651_1_1193 :
    Nat :=
  Nat.add ec24948_5651_1_1167 ec24948_5651_1_1170

theorem ec24948_5651_1_1194 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_89 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_815 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_35 (ec24948_5651_1_89 T) (ec24948_5651_1_701 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_692 g) (ec24948_5651_1_815 g T) (ec24948_5651_1_1110 T) (ec24948_5651_1_1103 g) (@ec24948_5651_1_601 T ec24948_5651_1_227 (ec24948_5651_1_692 g) (ec24948_5651_1_815 g T) ec24948_5651_1_227 (ec24948_5651_1_815 g T) (@ec24948_5651_1_602 T (ec24948_5651_1_560 g) ec24948_5651_1_227 (ec24948_5651_1_769 g T) ec24948_5651_1_227 (ec24948_5651_1_815 g T) (ec24948_5651_1_1011 g T) (ec24948_5651_1_604 T) (ec24948_5651_1_821 g T)) (ec24948_5651_1_702 g) (ec24948_5651_1_821 g T))

theorem ec24948_5651_1_1195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)) (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_249 ec24948_5651_1_108) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1042 g T ec24948_5651_1_108 (ec24948_5651_1_613 g T) (ec24948_5651_1_764 g T) (ec24948_5651_1_1190 g T)

theorem ec24948_5651_1_1196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) ec24948_5651_1_108 (ec24948_5651_1_764 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1041 g T ec24948_5651_1_108 (ec24948_5651_1_613 g T) (ec24948_5651_1_764 g T) (ec24948_5651_1_1190 g T)

theorem ec24948_5651_1_1198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_146 (ec24948_5651_1_825 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1066 g T ec24948_5651_1_146 (ec24948_5651_1_613 g T) (ec24948_5651_1_825 g T) (ec24948_5651_1_1192 g T)

theorem ec24948_5651_1_1199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_272 ec24948_5651_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1064 g T ec24948_5651_1_146 (ec24948_5651_1_613 g T) (ec24948_5651_1_825 g T) (ec24948_5651_1_1192 g T)

theorem ec24948_5651_1_1205 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_95 (ec24948_5651_1_667 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1066 g T ec24948_5651_1_95 (ec24948_5651_1_535 g T) (ec24948_5651_1_667 g T) (ec24948_5651_1_1198 g T)

theorem ec24948_5651_1_1206 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_5651_1_584 g T).1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_311 g) (ec24948_5651_1_89 T)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_140 g) (ec24948_5651_1_324 g) (ec24948_5651_1_1173 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24948_5651_1_324 g) (ec24948_5651_1_140 g) (ec24948_5651_1_513 g))) (ec24948_5651_1_574 T hT)) (ec24948_5651_1_1184 g)

theorem ec24948_5651_1_1209 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_1 (ec24948_5651_1_430 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1066 g T ec24948_5651_1_1 (ec24948_5651_1_484 g T) (ec24948_5651_1_430 g T) (ec24948_5651_1_1205 g T)

theorem ec24948_5651_1_1212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_262 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (ec24948_5651_1_907 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_35 (ec24948_5651_1_262 g T) (ec24948_5651_1_817 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec24948_5651_1_691 g) (ec24948_5651_1_907 g T) (@ec24948_5651_1_35 (ec24948_5651_1_26 g) (ec24948_5651_1_255 (ec24948_5651_1_575 g) ec24948_5651_1_227) (ec24948_5651_1_89 T) (ec24948_5651_1_701 T) (ec24948_5651_1_817 g T) (@ec24948_5651_1_66 (ec24948_5651_1_575 g) (ec24948_5651_1_26 g) ec24948_5651_1_226 ec24948_5651_1_264 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_575 g) (ec24948_5651_1_575 g)) (@Eq.{1} Real (ec24948_5651_1_575 g) (ec24948_5651_1_575 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_575 g) (ec24948_5651_1_575 g)) (@Eq.{1} Real (ec24948_5651_1_575 g) (ec24948_5651_1_575 g))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_575 g) (ec24948_5651_1_503 g _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_575 g)))) (ec24948_5651_1_1110 T) (@ec24948_5651_1_59 (ec24948_5651_1_575 g) ec24948_5651_1_227 (ec24948_5651_1_701 T) (ec24948_5651_1_817 g T) ec24948_5651_1_227 (ec24948_5651_1_817 g T) (@ec24948_5651_1_45 (ec24948_5651_1_575 g) (ec24948_5651_1_581 T) ec24948_5651_1_227 (ec24948_5651_1_772 g T) ec24948_5651_1_227 (ec24948_5651_1_817 g T) (@ec24948_5651_1_29 (ec24948_5651_1_575 g) ec24948_5651_1_241 (ec24948_5651_1_575 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (ec24948_5651_1_474 (ec24948_5651_1_26 g) ec24948_5651_1_226 ec24948_5651_1_836)) (ec24948_5651_1_34 (ec24948_5651_1_575 g)) (ec24948_5651_1_823 g T)) (ec24948_5651_1_718 T) (ec24948_5651_1_823 g T))) (@ec24948_5651_1_66 (ec24948_5651_1_572 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec24948_5651_1_226 ec24948_5651_1_264 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_572 g) (ec24948_5651_1_572 g)) (@Eq.{1} Real (ec24948_5651_1_572 g) (ec24948_5651_1_572 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_572 g) (ec24948_5651_1_572 g)) (@Eq.{1} Real (ec24948_5651_1_572 g) (ec24948_5651_1_572 g))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_572 g) (ec24948_5651_1_497 g _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_572 g)))) (@ec24948_5651_1_59 (ec24948_5651_1_772 g T) ec24948_5651_1_227 (ec24948_5651_1_691 g) (ec24948_5651_1_907 g T) ec24948_5651_1_227 (ec24948_5651_1_907 g T) (@ec24948_5651_1_45 (ec24948_5651_1_772 g T) (ec24948_5651_1_572 g) ec24948_5651_1_227 (ec24948_5651_1_857 g T) ec24948_5651_1_227 (ec24948_5651_1_907 g T) (@ec24948_5651_1_22 (ec24948_5651_1_575 g) (ec24948_5651_1_572 g) (ec24948_5651_1_760 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_274 (ec24948_5651_1_572 g) (ec24948_5651_1_572 g) (ec24948_5651_1_26 g) ec24948_5651_1_226 (ec24948_5651_1_478 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec24948_5651_1_226 ec24948_5651_1_836))) (ec24948_5651_1_34 (ec24948_5651_1_772 g T)) (ec24948_5651_1_911 g T)) (ec24948_5651_1_42 (ec24948_5651_1_691 g)) (ec24948_5651_1_911 g T))

theorem ec24948_5651_1_1220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_972 g T) (ec24948_5651_1_692 g)) (ec24948_5651_1_1005 g T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_438 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_1005 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_35 (ec24948_5651_1_438 g T) (ec24948_5651_1_972 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_692 g) (ec24948_5651_1_1005 g T) (@ec24948_5651_1_35 (ec24948_5651_1_344 g) (ec24948_5651_1_863 g) (ec24948_5651_1_89 T) (ec24948_5651_1_701 T) (ec24948_5651_1_972 g T) (@ec24948_5651_1_7 (ec24948_5651_1_206 g) (ec24948_5651_1_864 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5651_1_690 g) (ec24948_5651_1_863 g) (@ec24948_5651_1_715 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5651_1_690 g) (ec24948_5651_1_864 g) (ec24948_5651_1_1106 g) (ec24948_5651_1_1104 g) (@ec24948_5651_1_276 (ec24948_5651_1_690 g) (ec24948_5651_1_690 g) (ec24948_5651_1_564 g) (ec24948_5651_1_46 (ec24948_5651_1_690 g)))) (ec24948_5651_1_1104 g) (@ec24948_5651_1_56 (ec24948_5651_1_690 g) (ec24948_5651_1_690 g) (ec24948_5651_1_689 g) (ec24948_5651_1_564 g) (@ec24948_5651_1_11 (ec24948_5651_1_573 g) ec24948_5651_1_227 (ec24948_5651_1_573 g) ec24948_5651_1_227 (ec24948_5651_1_568 g) ec24948_5651_1_227 (@ec24948_5651_1_43 ec24948_5651_1_241 ec24948_5651_1_241 ec24948_5651_1_235 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_393 ec24948_5651_1_241) (nat_lit 2) ec24948_5651_1_198 (@ec24948_5651_1_384 ec24948_5651_1_241 ec24948_5651_1_241 (nat_lit 1) (nat_lit 1) (nat_lit 2) ec24948_5651_1_307 ec24948_5651_1_233 ec24948_5651_1_233 ec24948_5651_1_53))) ec24948_5651_1_280))) (ec24948_5651_1_1110 T) (@ec24948_5651_1_59 (ec24948_5651_1_564 g) (ec24948_5651_1_689 g) (ec24948_5651_1_701 T) (ec24948_5651_1_816 g T) (ec24948_5651_1_814 g T) (ec24948_5651_1_972 g T) (@ec24948_5651_1_45 (ec24948_5651_1_564 g) (ec24948_5651_1_581 T) ec24948_5651_1_227 (ec24948_5651_1_768 g T) ec24948_5651_1_227 (ec24948_5651_1_816 g T) (@ec24948_5651_1_274 (ec24948_5651_1_581 T) (ec24948_5651_1_581 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226 (ec24948_5651_1_478 (ec24948_5651_1_89 T) ec24948_5651_1_226 ec24948_5651_1_836)) (ec24948_5651_1_34 (ec24948_5651_1_564 g)) (ec24948_5651_1_9 (ec24948_5651_1_816 g T))) (ec24948_5651_1_1164 g T) (@ec24948_5651_1_276 (ec24948_5651_1_814 g T) (ec24948_5651_1_814 g T) (ec24948_5651_1_768 g T) (ec24948_5651_1_46 (ec24948_5651_1_814 g T))))) (ec24948_5651_1_1103 g)

theorem ec24948_5651_1_1224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 192) ec24948_5651_1_272 (Nat.add (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec24948_5651_1_300) ec24948_5651_1_371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) s → @LE.le.{0} Real Real.instLE (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_383 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_383 g T)) ec24948_5651_1_371 (Nat.mul (nat_lit 4) ec24948_5651_1_300) (ec24948_5651_1_1199 g T) (ec24948_5651_1_1072 g T (ec24948_5651_1_383 g T) ec24948_5651_1_300 (nat_lit 4) (ec24948_5651_1_1063 g T (nat_lit 1) (ec24948_5651_1_383 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192)) (ec24948_5651_1_1209 g T)))

theorem ec24948_5651_1_1225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 192) ec24948_5651_1_272 (Nat.add (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (Nat.mul (nat_lit 4) ec24948_5651_1_300) ec24948_5651_1_371)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) s → @LE.le.{0} Real Real.instLE (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_383 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1224 g T (nat_lit 2)

theorem ec24948_5651_1_1226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) s → @LE.le.{0} Real Real.instLE (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_383 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1225 g T (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_5651_1_1227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) (Nat.add ec24948_5651_1_944 ec24948_5651_1_905) Bool.true → @LE.le.{0} Real Real.instLE (ec24948_5651_1_613 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_383 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1226 g T Bool.true

theorem ec24948_5651_1_1240 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_254 g T) (ec24948_5651_1_464 g)) (ec24948_5651_1_1006 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_843 g T (ec24948_5651_1_464 g) (ec24948_5651_1_862 g) (ec24948_5651_1_1006 g T) (ec24948_5651_1_1194 g T) (@ec24948_5651_1_715 g (ec24948_5651_1_417 g) (ec24948_5651_1_693 g) (ec24948_5651_1_862 g) (ec24948_5651_1_1106 g) (@ec24948_5651_1_35 ec24948_5651_1_319 (ec24948_5651_1_402 ec24948_5651_1_227) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5651_1_690 g) (ec24948_5651_1_693 g) (@ec24948_5651_1_16 ec24948_5651_1_319 (nat_lit 4) (@ec24948_5651_1_147 ec24948_5651_1_319 (nat_lit 4) (@Eq.refl.{1} Real (ec24948_5651_1_23 (ec24948_5651_1_31 ec24948_5651_1_157 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 2))))))) (ec24948_5651_1_1104 g) (@ec24948_5651_1_59 ec24948_5651_1_232 ec24948_5651_1_227 (ec24948_5651_1_690 g) (ec24948_5651_1_693 g) ec24948_5651_1_227 (ec24948_5651_1_693 g) (@ec24948_5651_1_45 ec24948_5651_1_232 (ec24948_5651_1_573 g) ec24948_5651_1_227 (ec24948_5651_1_567 g) ec24948_5651_1_227 (ec24948_5651_1_693 g) (@ec24948_5651_1_29 ec24948_5651_1_232 ec24948_5651_1_241 ec24948_5651_1_232 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_256 ec24948_5651_1_232 ec24948_5651_1_241) (nat_lit 4) ec24948_5651_1_198 (@ec24948_5651_1_310 ec24948_5651_1_232 ec24948_5651_1_241 (nat_lit 4) (nat_lit 1) (nat_lit 4) ec24948_5651_1_303 ec24948_5651_1_230 ec24948_5651_1_233 ec24948_5651_1_10))) (ec24948_5651_1_34 ec24948_5651_1_232) (ec24948_5651_1_705 g)) (ec24948_5651_1_709 g) (ec24948_5651_1_705 g))) (@ec24948_5651_1_276 (ec24948_5651_1_693 g) (ec24948_5651_1_693 g) (ec24948_5651_1_564 g) (ec24948_5651_1_46 (ec24948_5651_1_693 g)))) (@ec24948_5651_1_805 g T (ec24948_5651_1_862 g) (ec24948_5651_1_1006 g T) ec24948_5651_1_227 (ec24948_5651_1_1006 g T) (@ec24948_5651_1_778 g T (ec24948_5651_1_564 g) (ec24948_5651_1_693 g) (ec24948_5651_1_853 g T) (ec24948_5651_1_904 g T) (ec24948_5651_1_1006 g T) (@ec24948_5651_1_777 g T ec24948_5651_1_241 (ec24948_5651_1_769 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226 (@ec24948_5651_1_588 g ec24948_5651_1_241 (ec24948_5651_1_560 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (ec24948_5651_1_474 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 ec24948_5651_1_836))) (@ec24948_5651_1_778 g T (ec24948_5651_1_567 g) ec24948_5651_1_227 (ec24948_5651_1_854 g T) ec24948_5651_1_227 (ec24948_5651_1_904 g T) (@ec24948_5651_1_777 g T ec24948_5651_1_232 (ec24948_5651_1_766 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (@ec24948_5651_1_588 g ec24948_5651_1_232 (ec24948_5651_1_554 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_274 ec24948_5651_1_232 ec24948_5651_1_232 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_399 ec24948_5651_1_232) (nat_lit 4) ec24948_5651_1_198 (@ec24948_5651_1_434 ec24948_5651_1_232 (nat_lit 1) (nat_lit 4) (nat_lit 4) ec24948_5651_1_303 ec24948_5651_1_233 ec24948_5651_1_230 ec24948_5651_1_10))))) (ec24948_5651_1_776 g T) (ec24948_5651_1_9 (ec24948_5651_1_904 g T))) (@ec24948_5651_1_276 (ec24948_5651_1_904 g T) (ec24948_5651_1_904 g T) (ec24948_5651_1_853 g T) (ec24948_5651_1_46 (ec24948_5651_1_904 g T)))) (ec24948_5651_1_42 (ec24948_5651_1_862 g)) (ec24948_5651_1_9 (ec24948_5651_1_1006 g T)))

theorem ec24948_5651_1_1241 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5651_1_1093 g T) (ec24948_5651_1_1093 g T)) ec24948_5651_1_227 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_60 (ec24948_5651_1_1093 g T) (ec24948_5651_1_1093 g T) (ec24948_5651_1_255 (ec24948_5651_1_842 g T) (ec24948_5651_1_1051 g T)) ec24948_5651_1_227 (@ec24948_5651_1_64 (ec24948_5651_1_853 g T) (ec24948_5651_1_1053 g T) (ec24948_5651_1_842 g T) (ec24948_5651_1_1051 g T) (@ec24948_5651_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226 (ec24948_5651_1_769 g T) (ec24948_5651_1_757 g T) (@ec24948_5651_1_316 T (ec24948_5651_1_560 g) (ec24948_5651_1_544 g) (@ec24948_5651_1_309 g ec24948_5651_1_241 ec24948_5651_1_201 ec24948_5651_1_860))) (@ec24948_5651_1_64 (ec24948_5651_1_854 g T) (ec24948_5651_1_1009 g T) (ec24948_5651_1_848 g T) (ec24948_5651_1_1004 g T) (@ec24948_5651_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (ec24948_5651_1_766 g T) (ec24948_5651_1_756 g T) (@ec24948_5651_1_316 T (ec24948_5651_1_554 g) (ec24948_5651_1_541 g) (@ec24948_5651_1_309 g ec24948_5651_1_232 ec24948_5651_1_200 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_5651_1_343 ec24948_5651_1_232) (Int.negOfNat (nat_lit 4)) ec24948_5651_1_127 (@ec24948_5651_1_419 ec24948_5651_1_232 (Int.ofNat (nat_lit 4)) (Int.negOfNat (nat_lit 4)) ec24948_5651_1_370 ec24948_5651_1_449 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 4)))))))) (@ec24948_5651_1_64 (ec24948_5651_1_852 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_847 g T) (ec24948_5651_1_900 g T) (@ec24948_5651_1_316 T (ec24948_5651_1_758 g) (ec24948_5651_1_750 g) (@ec24948_5651_1_309 g (ec24948_5651_1_561 g) (ec24948_5651_1_543 g) (@ec24948_5651_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 ec24948_5651_1_241 ec24948_5651_1_201 ec24948_5651_1_860))) (@ec24948_5651_1_64 (ec24948_5651_1_857 g T) ec24948_5651_1_227 (ec24948_5651_1_851 g T) ec24948_5651_1_227 (@ec24948_5651_1_316 T (ec24948_5651_1_760 g) (ec24948_5651_1_751 g) (@ec24948_5651_1_54 (ec24948_5651_1_26 g) ec24948_5651_1_226 (ec24948_5651_1_572 g) (ec24948_5651_1_542 g) (@ec24948_5651_1_54 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec24948_5651_1_226 ec24948_5651_1_241 ec24948_5651_1_201 ec24948_5651_1_860))) ec24948_5651_1_61)))) (@ec24948_5651_1_33 (ec24948_5651_1_853 g T) (ec24948_5651_1_1053 g T) (ec24948_5651_1_842 g T) (ec24948_5651_1_1051 g T) ec24948_5651_1_227 (@ec24948_5651_1_55 (ec24948_5651_1_769 g T) (ec24948_5651_1_757 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226 (@ec24948_5651_1_55 (ec24948_5651_1_560 g) (ec24948_5651_1_544 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (ec24948_5651_1_392 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 ec24948_5651_1_882))) (@ec24948_5651_1_33 (ec24948_5651_1_854 g T) (ec24948_5651_1_1009 g T) (ec24948_5651_1_848 g T) (ec24948_5651_1_1004 g T) ec24948_5651_1_227 (@ec24948_5651_1_55 (ec24948_5651_1_766 g T) (ec24948_5651_1_756 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (@ec24948_5651_1_55 (ec24948_5651_1_554 g) (ec24948_5651_1_541 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_55 ec24948_5651_1_232 ec24948_5651_1_200 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (@ec24948_5651_1_173 (ec24948_5651_1_402 ec24948_5651_1_200) (nat_lit 0) (@ec24948_5651_1_359 ec24948_5651_1_232 ec24948_5651_1_200 (Int.ofNat (nat_lit 4)) (Int.negOfNat (nat_lit 4)) (Int.ofNat (nat_lit 0)) ec24948_5651_1_307 ec24948_5651_1_449 (ec24948_5651_1_175 (Int.negOfNat (nat_lit 4))) ec24948_5651_1_82))))) (@ec24948_5651_1_33 (ec24948_5651_1_852 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_847 g T) (ec24948_5651_1_900 g T) ec24948_5651_1_227 (@ec24948_5651_1_55 (ec24948_5651_1_758 g) (ec24948_5651_1_750 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_55 (ec24948_5651_1_561 g) (ec24948_5651_1_543 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (ec24948_5651_1_392 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 ec24948_5651_1_882))) (@ec24948_5651_1_33 (ec24948_5651_1_857 g T) ec24948_5651_1_227 (ec24948_5651_1_851 g T) ec24948_5651_1_227 ec24948_5651_1_227 (@ec24948_5651_1_55 (ec24948_5651_1_760 g) (ec24948_5651_1_751 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_55 (ec24948_5651_1_572 g) (ec24948_5651_1_542 g) (ec24948_5651_1_26 g) ec24948_5651_1_226 (ec24948_5651_1_392 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) ec24948_5651_1_226 ec24948_5651_1_882))) ec24948_5651_1_280))))

theorem ec24948_5651_1_1255 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_696 g T) (ec24948_5651_1_215 g)) (ec24948_5651_1_1010 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_35 (ec24948_5651_1_696 g T) (ec24948_5651_1_889 g T) (ec24948_5651_1_215 g) (ec24948_5651_1_812 g) (ec24948_5651_1_1010 g T) (@ec24948_5651_1_40 (ec24948_5651_1_203 T) (ec24948_5651_1_701 T) (ec24948_5651_1_576 g T) (ec24948_5651_1_741 g T) (ec24948_5651_1_889 g T) (@ec24948_5651_1_606 T (ec24948_5651_1_203 T) ec24948_5651_1_226 ec24948_5651_1_264 (ec24948_5651_1_1098 T)) (@ec24948_5651_1_35 ec24948_5651_1_410 ec24948_5651_1_465 (ec24948_5651_1_260 g T) (ec24948_5651_1_740 g T) (ec24948_5651_1_741 g T) (@ec24948_5651_1_16 ec24948_5651_1_410 (nat_lit 3) (@ec24948_5651_1_147 ec24948_5651_1_410 (nat_lit 3) ec24948_5651_1_304)) (@ec24948_5651_1_651 g T (ec24948_5651_1_260 g T) ec24948_5651_1_226 ec24948_5651_1_264 (ec24948_5651_1_1112 g T)) (ec24948_5651_1_1138 g T)) (@ec24948_5651_1_60 (ec24948_5651_1_701 T) (ec24948_5651_1_741 g T) (ec24948_5651_1_729 g T) (ec24948_5651_1_889 g T) (@ec24948_5651_1_64 (ec24948_5651_1_638 g T) ec24948_5651_1_227 (ec24948_5651_1_626 g T) ec24948_5651_1_227 (@ec24948_5651_1_54 (ec24948_5651_1_260 g T) ec24948_5651_1_226 ec24948_5651_1_229 ec24948_5651_1_199 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_5651_1_343 ec24948_5651_1_229) (Int.negOfNat (nat_lit 3)) ec24948_5651_1_127 (@ec24948_5651_1_419 ec24948_5651_1_229 (Int.ofNat (nat_lit 3)) (Int.negOfNat (nat_lit 3)) ec24948_5651_1_370 ec24948_5651_1_444 ec24948_5651_1_81))) ec24948_5651_1_61) (@ec24948_5651_1_276 (ec24948_5651_1_729 g T) (ec24948_5651_1_729 g T) (ec24948_5651_1_581 T) (ec24948_5651_1_46 (ec24948_5651_1_729 g T))))) (@ec24948_5651_1_35 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec24948_5651_1_694 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_692 g) (ec24948_5651_1_812 g) (ec24948_5651_1_1105 g) (ec24948_5651_1_1103 g) (@ec24948_5651_1_59 (ec24948_5651_1_561 g) ec24948_5651_1_227 (ec24948_5651_1_692 g) (ec24948_5651_1_812 g) ec24948_5651_1_227 (ec24948_5651_1_812 g) (@ec24948_5651_1_45 (ec24948_5651_1_561 g) (ec24948_5651_1_560 g) ec24948_5651_1_227 (ec24948_5651_1_758 g) ec24948_5651_1_227 (ec24948_5651_1_812 g) (@ec24948_5651_1_29 (ec24948_5651_1_561 g) ec24948_5651_1_241 (ec24948_5651_1_561 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (ec24948_5651_1_474 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 ec24948_5651_1_836)) (ec24948_5651_1_34 (ec24948_5651_1_561 g)) (ec24948_5651_1_818 g)) (ec24948_5651_1_702 g) (ec24948_5651_1_818 g))) (@ec24948_5651_1_601 T (ec24948_5651_1_729 g T) (ec24948_5651_1_812 g) (ec24948_5651_1_902 g T) (ec24948_5651_1_917 g T) (ec24948_5651_1_1010 g T) (@ec24948_5651_1_602 T (ec24948_5651_1_758 g) ec24948_5651_1_227 (ec24948_5651_1_852 g T) ec24948_5651_1_227 (ec24948_5651_1_902 g T) (@ec24948_5651_1_274 (ec24948_5651_1_758 g) (ec24948_5651_1_758 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_282 (ec24948_5651_1_561 g) (ec24948_5651_1_561 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (ec24948_5651_1_939 g))) (ec24948_5651_1_604 T) (ec24948_5651_1_909 g T)) (@ec24948_5651_1_59 (ec24948_5651_1_626 g T) ec24948_5651_1_227 (ec24948_5651_1_812 g) (ec24948_5651_1_917 g T) ec24948_5651_1_227 (ec24948_5651_1_917 g T) (@ec24948_5651_1_45 (ec24948_5651_1_626 g T) (ec24948_5651_1_758 g) ec24948_5651_1_227 (ec24948_5651_1_868 g T) ec24948_5651_1_227 (ec24948_5651_1_917 g T) (@ec24948_5651_1_640 g T (ec24948_5651_1_561 g) (ec24948_5651_1_787 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (@ec24948_5651_1_640 g T ec24948_5651_1_241 (ec24948_5651_1_626 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 (@ec24948_5651_1_22 ec24948_5651_1_199 ec24948_5651_1_241 ec24948_5651_1_199 (ec24948_5651_1_260 g T) ec24948_5651_1_226 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec24948_5651_1_256 ec24948_5651_1_199 ec24948_5651_1_241) (Int.negOfNat (nat_lit 3)) ec24948_5651_1_127 (@Mathlib.Meta.NormNum.isInt_mul.{0} Real ec24948_5651_1_127 ec24948_5651_1_312 ec24948_5651_1_199 ec24948_5651_1_241 (Int.negOfNat (nat_lit 3)) (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 3)) (ec24948_5651_1_86 ec24948_5651_1_312) ec24948_5651_1_204 ec24948_5651_1_448 ec24948_5651_1_81))))) (ec24948_5651_1_34 (ec24948_5651_1_626 g T)) (ec24948_5651_1_922 g T)) (ec24948_5651_1_42 (ec24948_5651_1_812 g)) (ec24948_5651_1_922 g T)) (@ec24948_5651_1_276 (ec24948_5651_1_917 g T) (ec24948_5651_1_917 g T) (ec24948_5651_1_852 g T) (ec24948_5651_1_46 (ec24948_5651_1_917 g T))))

theorem ec24948_5651_1_1270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_901 g T) (ec24948_5651_1_902 g T)) (ec24948_5651_1_1007 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_526 g T) (ec24948_5651_1_366 g T)) (ec24948_5651_1_1007 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_7 (ec24948_5651_1_526 g T) (ec24948_5651_1_901 g T) (ec24948_5651_1_366 g T) (ec24948_5651_1_902 g T) (ec24948_5651_1_1007 g T) (@ec24948_5651_1_35 (ec24948_5651_1_481 g T) (ec24948_5651_1_814 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_692 g) (ec24948_5651_1_901 g T) (@ec24948_5651_1_35 (ec24948_5651_1_418 g) (ec24948_5651_1_689 g) (ec24948_5651_1_89 T) (ec24948_5651_1_701 T) (ec24948_5651_1_814 g T) (@ec24948_5651_1_35 ec24948_5651_1_339 (ec24948_5651_1_386 ec24948_5651_1_227) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (ec24948_5651_1_690 g) (ec24948_5651_1_689 g) (@ec24948_5651_1_16 ec24948_5651_1_339 (nat_lit 2) (@ec24948_5651_1_147 ec24948_5651_1_339 (nat_lit 2) (@Eq.refl.{1} Real (ec24948_5651_1_2 (ec24948_5651_1_39 ec24948_5651_1_157 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0))))))) (ec24948_5651_1_1104 g) (@ec24948_5651_1_59 ec24948_5651_1_235 ec24948_5651_1_227 (ec24948_5651_1_690 g) (ec24948_5651_1_689 g) ec24948_5651_1_227 (ec24948_5651_1_689 g) (@ec24948_5651_1_45 ec24948_5651_1_235 (ec24948_5651_1_573 g) ec24948_5651_1_227 (ec24948_5651_1_568 g) ec24948_5651_1_227 (ec24948_5651_1_689 g) (ec24948_5651_1_480 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 ec24948_5651_1_834) (ec24948_5651_1_34 ec24948_5651_1_235) (ec24948_5651_1_708 g)) (ec24948_5651_1_709 g) (ec24948_5651_1_708 g))) (ec24948_5651_1_1110 T) (ec24948_5651_1_1164 g T)) (ec24948_5651_1_1103 g) (ec24948_5651_1_1178 g T)) (@ec24948_5651_1_843 g T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec24948_5651_1_694 g) (ec24948_5651_1_902 g T) (ec24948_5651_1_1194 g T) (ec24948_5651_1_1105 g) (@ec24948_5651_1_805 g T (ec24948_5651_1_694 g) (ec24948_5651_1_902 g T) ec24948_5651_1_227 (ec24948_5651_1_902 g T) (@ec24948_5651_1_778 g T (ec24948_5651_1_561 g) ec24948_5651_1_227 (ec24948_5651_1_852 g T) ec24948_5651_1_227 (ec24948_5651_1_902 g T) (@ec24948_5651_1_588 g (ec24948_5651_1_561 g) (ec24948_5651_1_758 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_274 (ec24948_5651_1_561 g) (ec24948_5651_1_561 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (ec24948_5651_1_939 g))) (ec24948_5651_1_776 g T) (ec24948_5651_1_909 g T)) (ec24948_5651_1_707 g) (ec24948_5651_1_909 g T)))

theorem ec24948_5651_1_1271 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_438 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_1005 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1220 g T (@ec24948_5651_1_59 (ec24948_5651_1_768 g T) (ec24948_5651_1_814 g T) (ec24948_5651_1_692 g) (ec24948_5651_1_906 g T) (ec24948_5651_1_901 g T) (ec24948_5651_1_1005 g T) (@ec24948_5651_1_45 (ec24948_5651_1_768 g T) (ec24948_5651_1_560 g) ec24948_5651_1_227 (ec24948_5651_1_853 g T) ec24948_5651_1_227 (ec24948_5651_1_906 g T) (@ec24948_5651_1_22 (ec24948_5651_1_581 T) (ec24948_5651_1_560 g) (ec24948_5651_1_769 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226 (ec24948_5651_1_1011 g T)) (ec24948_5651_1_34 (ec24948_5651_1_768 g T)) (ec24948_5651_1_9 (ec24948_5651_1_906 g T))) (ec24948_5651_1_1178 g T) (@ec24948_5651_1_276 (ec24948_5651_1_901 g T) (ec24948_5651_1_901 g T) (ec24948_5651_1_853 g T) (ec24948_5651_1_46 (ec24948_5651_1_901 g T))))

theorem ec24948_5651_1_1272 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_865 g T) (ec24948_5651_1_1095 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1010 g T) (ec24948_5651_1_1095 g T)) (ec24948_5651_1_1093 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_763 g T) (ec24948_5651_1_865 g T)) (ec24948_5651_1_1093 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_7 (ec24948_5651_1_763 g T) (ec24948_5651_1_1010 g T) (ec24948_5651_1_865 g T) (ec24948_5651_1_1095 g T) (ec24948_5651_1_1093 g T) (ec24948_5651_1_1255 g T)

theorem ec24948_5651_1_1274 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_921 g T) (ec24948_5651_1_907 g T)) (ec24948_5651_1_1014 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_535 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_1014 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_7 (ec24948_5651_1_535 g T) (ec24948_5651_1_921 g T) (ec24948_5651_1_367 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_1014 g T) (@ec24948_5651_1_35 (ec24948_5651_1_485 g T) (ec24948_5651_1_828 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (ec24948_5651_1_692 g) (ec24948_5651_1_921 g T) (@ec24948_5651_1_35 (ec24948_5651_1_442 g T) (ec24948_5651_1_741 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (ec24948_5651_1_694 g) (ec24948_5651_1_828 g T) (@ec24948_5651_1_35 ec24948_5651_1_337 ec24948_5651_1_465 (ec24948_5651_1_129 g T) (ec24948_5651_1_740 g T) (ec24948_5651_1_741 g T) (@ec24948_5651_1_16 ec24948_5651_1_337 (nat_lit 3) (@ec24948_5651_1_147 ec24948_5651_1_337 (nat_lit 3) ec24948_5651_1_304)) (@ec24948_5651_1_651 g T (ec24948_5651_1_129 g T) ec24948_5651_1_226 ec24948_5651_1_264 (ec24948_5651_1_1112 g T)) (ec24948_5651_1_1138 g T)) (ec24948_5651_1_1105 g) (@ec24948_5651_1_59 (ec24948_5651_1_638 g T) ec24948_5651_1_227 (ec24948_5651_1_694 g) (ec24948_5651_1_828 g T) ec24948_5651_1_227 (ec24948_5651_1_828 g T) (@ec24948_5651_1_45 (ec24948_5651_1_638 g T) (ec24948_5651_1_561 g) ec24948_5651_1_227 (ec24948_5651_1_791 g T) ec24948_5651_1_227 (ec24948_5651_1_828 g T) (@ec24948_5651_1_29 (ec24948_5651_1_638 g T) ec24948_5651_1_241 (ec24948_5651_1_638 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 (ec24948_5651_1_954 g T)) (ec24948_5651_1_34 (ec24948_5651_1_638 g T)) (ec24948_5651_1_833 g T)) (ec24948_5651_1_707 g) (ec24948_5651_1_833 g T))) (ec24948_5651_1_1103 g) (@ec24948_5651_1_59 (ec24948_5651_1_791 g T) ec24948_5651_1_227 (ec24948_5651_1_692 g) (ec24948_5651_1_921 g T) ec24948_5651_1_227 (ec24948_5651_1_921 g T) (@ec24948_5651_1_45 (ec24948_5651_1_791 g T) (ec24948_5651_1_560 g) ec24948_5651_1_227 (ec24948_5651_1_870 g T) ec24948_5651_1_227 (ec24948_5651_1_921 g T) (@ec24948_5651_1_29 (ec24948_5651_1_791 g T) ec24948_5651_1_241 (ec24948_5651_1_791 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (@ec24948_5651_1_22 (ec24948_5651_1_638 g T) ec24948_5651_1_241 (ec24948_5651_1_638 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 (ec24948_5651_1_954 g T))) (ec24948_5651_1_34 (ec24948_5651_1_791 g T)) (ec24948_5651_1_927 g T)) (ec24948_5651_1_702 g) (ec24948_5651_1_927 g T))) (ec24948_5651_1_1212 g T)

theorem ec24948_5651_1_1275 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_526 g T) (ec24948_5651_1_366 g T)) (ec24948_5651_1_1007 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1270 g T (@ec24948_5651_1_276 (ec24948_5651_1_902 g T) (ec24948_5651_1_902 g T) (ec24948_5651_1_855 g T) (ec24948_5651_1_46 (ec24948_5651_1_902 g T)))

theorem ec24948_5651_1_1280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_367 g T) (ec24948_5651_1_907 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1005 g T) (ec24948_5651_1_907 g T)) (ec24948_5651_1_1052 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_482 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_1052 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_7 (ec24948_5651_1_482 g T) (ec24948_5651_1_1005 g T) (ec24948_5651_1_367 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_1052 g T) (ec24948_5651_1_1271 g T)

theorem ec24948_5651_1_1281 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_535 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_1014 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1274 g T (@ec24948_5651_1_13 (ec24948_5651_1_921 g T) ec24948_5651_1_227 (ec24948_5651_1_921 g T) (ec24948_5651_1_857 g T) (ec24948_5651_1_927 g T))

theorem ec24948_5651_1_1292 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_578 g T) (ec24948_5651_1_1006 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1014 g T) (ec24948_5651_1_1006 g T)) (ec24948_5651_1_1095 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T)) (ec24948_5651_1_1095 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_7 (ec24948_5651_1_687 g T) (ec24948_5651_1_1014 g T) (ec24948_5651_1_578 g T) (ec24948_5651_1_1006 g T) (ec24948_5651_1_1095 g T) (ec24948_5651_1_1281 g T)

theorem ec24948_5651_1_1331 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1005 g T) (ec24948_5651_1_907 g T)) (ec24948_5651_1_1052 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_482 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_1052 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1280 g T (ec24948_5651_1_1212 g T)

theorem ec24948_5651_1_1343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_482 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_1052 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1331 g T (@ec24948_5651_1_56 (ec24948_5651_1_901 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_1008 g T) (ec24948_5651_1_853 g T) (@ec24948_5651_1_276 (ec24948_5651_1_907 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_855 g T) (ec24948_5651_1_46 (ec24948_5651_1_907 g T))))

theorem ec24948_5651_1_1355 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_711 g T) (ec24948_5651_1_1007 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1052 g T) (ec24948_5651_1_1007 g T)) (ec24948_5651_1_1093 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_647 g T) (ec24948_5651_1_711 g T)) (ec24948_5651_1_1093 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_7 (ec24948_5651_1_647 g T) (ec24948_5651_1_1052 g T) (ec24948_5651_1_711 g T) (ec24948_5651_1_1007 g T) (ec24948_5651_1_1093 g T) (ec24948_5651_1_1343 g T)

theorem ec24948_5651_1_1388 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1014 g T) (ec24948_5651_1_1006 g T)) (ec24948_5651_1_1095 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T)) (ec24948_5651_1_1095 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1292 g T (ec24948_5651_1_1240 g T)

theorem ec24948_5651_1_1403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T)) (ec24948_5651_1_1095 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1388 g T (@ec24948_5651_1_1016 g T (ec24948_5651_1_904 g T) (ec24948_5651_1_1055 g T) (ec24948_5651_1_853 g T) (@ec24948_5651_1_1016 g T ec24948_5651_1_227 (ec24948_5651_1_1014 g T) (ec24948_5651_1_854 g T) (ec24948_5651_1_9 (ec24948_5651_1_1014 g T))))

theorem ec24948_5651_1_1459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1052 g T) (ec24948_5651_1_1007 g T)) (ec24948_5651_1_1093 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_647 g T) (ec24948_5651_1_711 g T)) (ec24948_5651_1_1093 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1355 g T (ec24948_5651_1_1275 g T)

theorem ec24948_5651_1_1473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_647 g T) (ec24948_5651_1_711 g T)) (ec24948_5651_1_1093 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1459 g T (@ec24948_5651_1_56 (ec24948_5651_1_1008 g T) (ec24948_5651_1_1007 g T) (ec24948_5651_1_1053 g T) (ec24948_5651_1_853 g T) (@ec24948_5651_1_11 (ec24948_5651_1_855 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_855 g T) (ec24948_5651_1_902 g T) (ec24948_5651_1_854 g T) (ec24948_5651_1_1009 g T) (@ec24948_5651_1_43 (ec24948_5651_1_770 g T) (ec24948_5651_1_770 g T) (ec24948_5651_1_766 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 (@ec24948_5651_1_43 (ec24948_5651_1_569 g) (ec24948_5651_1_569 g) (ec24948_5651_1_554 g) (ec24948_5651_1_89 T) ec24948_5651_1_226 (@ec24948_5651_1_43 ec24948_5651_1_235 ec24948_5651_1_235 ec24948_5651_1_232 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5651_1_386 ec24948_5651_1_235) (nat_lit 4) ec24948_5651_1_198 (@ec24948_5651_1_384 ec24948_5651_1_235 ec24948_5651_1_235 (nat_lit 2) (nat_lit 2) (nat_lit 4) ec24948_5651_1_307 ec24948_5651_1_240 ec24948_5651_1_240 ec24948_5651_1_10))))) (@ec24948_5651_1_13 (ec24948_5651_1_907 g T) ec24948_5651_1_227 (ec24948_5651_1_907 g T) (ec24948_5651_1_852 g T) (ec24948_5651_1_911 g T))))

theorem ec24948_5651_1_1480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_986 g T) (ec24948_5651_1_1093 g T) → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5651_1_1093 g T) (ec24948_5651_1_1093 g T)) ec24948_5651_1_227 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_227 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_40 (ec24948_5651_1_899 g T) (ec24948_5651_1_1093 g T) (ec24948_5651_1_986 g T) (ec24948_5651_1_1093 g T) ec24948_5651_1_227 (ec24948_5651_1_1473 g T)

theorem ec24948_5651_1_1481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_1010 g T) (ec24948_5651_1_1095 g T)) (ec24948_5651_1_1093 g T) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_763 g T) (ec24948_5651_1_865 g T)) (ec24948_5651_1_1093 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1272 g T (ec24948_5651_1_1403 g T)

theorem ec24948_5651_1_1496 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_763 g T) (ec24948_5651_1_865 g T)) (ec24948_5651_1_1093 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1481 g T (@ec24948_5651_1_1015 g T (ec24948_5651_1_1055 g T) (ec24948_5651_1_1053 g T) (ec24948_5651_1_853 g T) (@ec24948_5651_1_1015 g T (ec24948_5651_1_1014 g T) (ec24948_5651_1_1009 g T) (ec24948_5651_1_854 g T) (@ec24948_5651_1_56 (ec24948_5651_1_917 g T) (ec24948_5651_1_1014 g T) (ec24948_5651_1_907 g T) (ec24948_5651_1_852 g T) (@ec24948_5651_1_13 (ec24948_5651_1_917 g T) (ec24948_5651_1_921 g T) ec24948_5651_1_227 (ec24948_5651_1_857 g T) (@ec24948_5651_1_33 (ec24948_5651_1_868 g T) ec24948_5651_1_227 (ec24948_5651_1_870 g T) ec24948_5651_1_227 ec24948_5651_1_227 (@ec24948_5651_1_55 (ec24948_5651_1_787 g T) (ec24948_5651_1_791 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 (@ec24948_5651_1_55 (ec24948_5651_1_626 g T) (ec24948_5651_1_638 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 (@ec24948_5651_1_55 ec24948_5651_1_199 ec24948_5651_1_229 (ec24948_5651_1_260 g T) ec24948_5651_1_226 (@ec24948_5651_1_173 (ec24948_5651_1_255 ec24948_5651_1_199 ec24948_5651_1_229) (nat_lit 0) (@ec24948_5651_1_359 ec24948_5651_1_199 ec24948_5651_1_229 (Int.negOfNat (nat_lit 3)) (Int.ofNat (nat_lit 3)) (Int.ofNat (nat_lit 0)) ec24948_5651_1_307 ec24948_5651_1_204 ec24948_5651_1_444 ec24948_5651_1_82))))) ec24948_5651_1_280)))))

theorem ec24948_5651_1_1628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5651_1_1093 g T) (ec24948_5651_1_1093 g T)) ec24948_5651_1_227 → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_227 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1480 g T (ec24948_5651_1_1496 g T)

theorem ec24948_5651_1_1631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_227 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1628 g T (ec24948_5651_1_1241 g T)

theorem ec24948_5651_1_1632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5651_1_24) ec24948_5651_1_227 ec24948_5651_1_227 → @Eq.{1} Real ec24948_5651_1_291 ec24948_5651_1_227 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5651_1_24) (ec24948_5651_1_83 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_291 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Mathlib.Tactic.Ring.le_congr.{0} Real (@Preorder.toLE.{0} Real ec24948_5651_1_24) (ec24948_5651_1_83 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_227 ec24948_5651_1_227 ec24948_5651_1_291 (ec24948_5651_1_1631 g T)

theorem ec24948_5651_1_1633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_291 ec24948_5651_1_227 → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5651_1_24) (ec24948_5651_1_83 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_291 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1632 g T (@le_refl.{0} Real ec24948_5651_1_24 ec24948_5651_1_227)

theorem ec24948_5651_1_1634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec24948_5651_1_24) (ec24948_5651_1_83 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T)) ec24948_5651_1_291 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1633 g T (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec24948_5651_1_291 (@ec24948_5651_1_147 ec24948_5651_1_291 (nat_lit 0) ec24948_5651_1_154))

theorem ec24948_5651_1_1635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Mathlib.Tactic.LinearCombination.le_rearrange.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid (ec24948_5651_1_899 g T) (ec24948_5651_1_986 g T) (ec24948_5651_1_1634 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

@[reducible] noncomputable def ec98438_982_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec98438_982_1_6

@[reducible] noncomputable def ec98438_982_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98438_982_1_18

@[reducible] noncomputable def ec98438_982_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_982_1_18

@[reducible] noncomputable def ec98438_982_1_36 :
    Nat :=
  ec98438_982_1_30 (nat_lit 1)

@[reducible] noncomputable def ec98438_982_1_38 :
    Nat :=
  ec98438_982_1_31 (nat_lit 1)

@[reducible] noncomputable def ec98438_982_1_42 :
    Nat :=
  Nat.add (nat_lit 0) ec98438_982_1_38

@[reducible] noncomputable def ec98438_982_1_45 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec98438_982_1_36

@[reducible] noncomputable def ec98438_982_1_47 :
    Nat :=
  ec98438_982_1_31 ec98438_982_1_6

@[reducible] noncomputable def ec98438_982_1_54 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec98438_982_1_42

theorem ec98438_982_1_55 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_20)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec98438_982_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_20) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_20 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec98438_982_1_67 :
    Nat :=
  Nat.add ec98438_982_1_45 ec98438_982_1_47

theorem ec98438_982_1_87 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_982_1_66 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98438_982_1_66 g) ec98438_982_1_27)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98438_982_1_66 g) ec98438_982_1_27)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec98438_982_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_982_1_66 g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_982_1_66 g) → @LE.le.{0} Real Real.instLE (ec98438_982_1_66 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec98438_982_1_66 g) ec98438_982_1_27) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec98438_982_1_66 g) ec98438_982_1_27 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec98438_982_1_107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec98438_982_1_102 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98438_982_1_102 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_982_1_102 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec98438_982_1_102 g))) (And (@LT.lt.{0} Real Real.instLT (ec98438_982_1_102 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec98438_982_1_102 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_982_1_102 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec98438_982_1_102 g))) (@LE.le.{0} Real Real.instLE (ec98438_982_1_102 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec98438_982_1_102 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec98438_982_1_102 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

theorem ec4053_1551_1_1231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Membership.mem.{0, 0} (Set.{0} Nat) (Filter.{0} Nat) (@Filter.instMembership.{0} Nat) ec4053_1551_1_32 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) x) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ And (@LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)) (ec4053_1551_1_357 x (ec4053_1551_1_434 g))) (And (@LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))) (ec4053_1551_1_357 x (ec4053_1551_1_434 g))) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)))) (ec4053_1551_1_389 g (Real.log (ec4053_1551_1_35 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))))))))) x) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Filter.univ_mem'.{0} Nat ec4053_1551_1_32 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) x) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ And (@LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)) (ec4053_1551_1_357 x (ec4053_1551_1_434 g))) (And (@LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))) (ec4053_1551_1_357 x (ec4053_1551_1_434 g))) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)))) (ec4053_1551_1_389 g (Real.log (ec4053_1551_1_35 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))))))))) x) (ec4053_1551_1_1230 g)

theorem ec4053_1551_1_1235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Membership.mem.{0, 0} (Set.{0} Nat) (Filter.{0} Nat) (@Filter.instMembership.{0} Nat) ec4053_1551_1_32 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1234 g x) (ec4053_1551_1_1232 g x)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1233 g x) (ec4053_1551_1_1232 g x)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1234 g x))) (ec4053_1551_1_389 g (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1233 g x))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Filter.mp_mem.{0} Nat ec4053_1551_1_32 (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) x) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1234 g x) (ec4053_1551_1_1232 g x)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1233 g x) (ec4053_1551_1_1232 g x)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1234 g x))) (ec4053_1551_1_389 g (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1233 g x))))))) (@Filter.eventually_ge_atTop.{0} Nat Nat.instPreorder (ec4053_1551_1_569 g)) (ec4053_1551_1_1231 g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Polynomial dimension growth and suitable aspect. -/
theorem dimensions :
    ∃ growth : ℕ, ∀ᶠ T : ℕ in atTop,
      Fintype.card (g.Row T) ≤ T ^ growth ∧
      Fintype.card (g.Col T) ≤ T ^ growth ∧
      log (Fintype.card (g.Row T)) ≤ g.scale.n + log (Fintype.card (g.Col T)) := by
  exact (@Exists.intro Nat (fun (growth : Nat) ↦ @Filter.Eventually Nat (fun (T : Nat) ↦ And (@LE.le Nat instLENat (ec4053_1551_1_1238 g T) (ec4053_1551_1_1236 growth T)) (And (@LE.le Nat instLENat (ec4053_1551_1_1237 g T) (ec4053_1551_1_1236 growth T)) (@LE.le Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1238 g T))) (ec4053_1551_1_389 g (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1237 g T))))))) ec4053_1551_1_32) (ec4053_1551_1_434 g) (ec4053_1551_1_1235 g))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

theorem ec74239_1547_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385 ec74239_1547_1_82 ec74239_1547_1_385 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec74239_1547_1_82 ec74239_1547_1_385

theorem ec74239_1547_1_432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386 ec74239_1547_1_65 ec74239_1547_1_386 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec74239_1547_1_65 ec74239_1547_1_386

theorem ec74239_1547_1_455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399 ec74239_1547_1_51 ec74239_1547_1_399 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399

theorem ec74239_1547_1_583 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399 ec74239_1547_1_6 ec74239_1547_1_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec74239_1547_1_51 ec74239_1547_1_399 ec74239_1547_1_6 ec74239_1547_1_328 ec74239_1547_1_153 ec74239_1547_1_455

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


