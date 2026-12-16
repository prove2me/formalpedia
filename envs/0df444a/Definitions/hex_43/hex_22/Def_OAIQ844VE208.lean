-- Prove2me | Definitions.hex_43.hex_22.Def_OAIQ844VE208
-- name    : OAIQ844VE208
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:42:14.019154+00:00
-- url     : https://prove2.me/theorems/4322d389-17c5-5afc-b666-e1f837c03f7a
-- title:
--   Definitions bundle OAIQ844VE208 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 401 declarations of OpenAI's Lean: 88 definitions and 313 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_1001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_109`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_168`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_171`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_178`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_198`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_213`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_221`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_222`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_271`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_295` and 48 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE187`, `OAIQ844VE189`, `OAIQ844VE190`, `OAIQ844VE191`, `OAIQ844VE192`, `OAIQ844VE193`, `OAIQ844VE194`, `OAIQ844VE195` and `OAIQ844VE196` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE222`, `OAIQ844VE223`, `OAIQ844VE224` and `OAIQ844VE225`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_5b.hex_31.Def_OAIQ844VE187
import Definitions.hex_fd.hex_d7.Def_OAIQ844VE189
import Definitions.hex_17.hex_d8.Def_OAIQ844VE190
import Definitions.hex_3e.hex_b0.Def_OAIQ844VE191
import Definitions.hex_f9.hex_7b.Def_OAIQ844VE192
import Definitions.hex_0a.hex_2a.Def_OAIQ844VE193
import Definitions.hex_de.hex_5d.Def_OAIQ844VE194
import Definitions.hex_2f.hex_ef.Def_OAIQ844VE195
import Definitions.hex_2b.hex_0d.Def_OAIQ844VE196

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec70422_1298_1_988 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) ec70422_1298_1_41 (ec70422_1298_1_782 n) :=
  fun (n : Real) ↦ ec70422_1298_1_848 n ec70422_1298_1_41 ec70422_1298_1_152 (ec70422_1298_1_782 n) (ec70422_1298_1_842 n)

omit [Fintype I] in
theorem ec70422_1298_1_1017 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 (ec70422_1298_1_824 n) ec70422_1298_1_26 (ec70422_1298_1_559 n) :=
  fun (n : Real) ↦ ec70422_1298_1_848 n ec70422_1298_1_26 (ec70422_1298_1_450 n) (ec70422_1298_1_559 n) (ec70422_1298_1_988 n)

omit [Fintype I] in
theorem ec70422_1298_1_1111 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_736 n) ec70422_1298_1_815 → @Eq.{1} Real (ec70422_1298_1_742 n) (ec70422_1298_1_736 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_814 ec70422_1298_1_815) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_742 n) (ec70422_1298_1_736 n) ec70422_1298_1_814 ec70422_1298_1_815 (ec70422_1298_1_1072 n ec70422_1298_1_538 (ec70422_1298_1_742 n) (ec70422_1298_1_1058 n) (ec70422_1298_1_1100 n))

omit [Fintype I] in
theorem ec70422_1298_1_1114 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_850 n) (Nat.add ec70422_1298_1_518 ec70422_1298_1_451) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_850 n) ec70422_1298_1_518 ec70422_1298_1_451 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1298_1_850 n) (ec70422_1298_1_541 n) (ec70422_1298_1_508 n) ec70422_1298_1_220 ec70422_1298_1_442 (ec70422_1298_1_846 n (nat_lit 1) (ec70422_1298_1_541 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_1298_1_1018 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1298_1_850 n) (ec70422_1298_1_450 n) ec70422_1298_1_152 ec70422_1298_1_243 ec70422_1298_1_322 (ec70422_1298_1_1019 n) (ec70422_1298_1_849 n ec70422_1298_1_43 ec70422_1298_1_152 (ec70422_1298_1_781 n) (ec70422_1298_1_843 n))) (ec70422_1298_1_471 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_850 n) ec70422_1298_1_152 (ec70422_1298_1_450 n) ec70422_1298_1_327 ec70422_1298_1_243 (ec70422_1298_1_846 n ec70422_1298_1_43 ec70422_1298_1_152 (ec70422_1298_1_781 n) (ec70422_1298_1_843 n)) (ec70422_1298_1_1019 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 152) ec70422_1298_1_98 (ec70422_1298_1_691 n) (Nat.add ec70422_1298_1_420 ec70422_1298_1_544) ec70422_1298_1_152 (ec70422_1298_1_450 n) (ec70422_1298_1_139 ec70422_1298_1_54) (ec70422_1298_1_158 ec70422_1298_1_10) (ec70422_1298_1_757 n ec70422_1298_1_54 ec70422_1298_1_152 (ec70422_1298_1_554 n) (ec70422_1298_1_762 n)) (ec70422_1298_1_756 n ec70422_1298_1_10 (ec70422_1298_1_450 n) ec70422_1298_1_252 (ec70422_1298_1_953 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70422_1298_1_768 n ec70422_1298_1_420 ec70422_1298_1_544 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_761 n) ec70422_1298_1_152 ec70422_1298_1_69 ec70422_1298_1_332 ec70422_1298_1_204 (ec70422_1298_1_756 n ec70422_1298_1_54 ec70422_1298_1_152 (ec70422_1298_1_554 n) (ec70422_1298_1_762 n)) (ec70422_1298_1_1006 n) ec70422_1298_1_548) (ec70422_1298_1_768 n ec70422_1298_1_427 ec70422_1298_1_345 Bool.true Bool.true (ec70422_1298_1_769 n ec70422_1298_1_135 (ec70422_1298_1_450 n) ec70422_1298_1_278 ec70422_1298_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_761 n) ec70422_1298_1_69 ec70422_1298_1_200 (nat_lit 36) (ec70422_1298_1_756 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 152)) (ec70422_1298_1_993 n))) (ec70422_1298_1_757 n ec70422_1298_1_10 (ec70422_1298_1_450 n) ec70422_1298_1_252 (ec70422_1298_1_953 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec70422_1298_1_135 (ec70422_1298_1_477 n) (ec70422_1298_1_450 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 164) ec70422_1298_1_113 (ec70422_1298_1_755 n) (Nat.add ec70422_1298_1_454 ec70422_1298_1_456) ec70422_1298_1_135 (ec70422_1298_1_477 n) (Nat.mul (nat_lit 36) ec70422_1298_1_160) (ec70422_1298_1_146 ec70422_1298_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1298_1_800 n) ec70422_1298_1_69 ec70422_1298_1_160 (nat_lit 36) (ec70422_1298_1_804 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164)) (ec70422_1298_1_996 n))) (ec70422_1298_1_802 n ec70422_1298_1_49 (ec70422_1298_1_477 n) (ec70422_1298_1_480 n) (ec70422_1298_1_796 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_800 n) ec70422_1298_1_454 ec70422_1298_1_456 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_800 n) ec70422_1298_1_422 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_800 n) ec70422_1298_1_134 (ec70422_1298_1_323 n) ec70422_1298_1_262 ec70422_1298_1_250 (ec70422_1298_1_805 n ec70422_1298_1_69 ec70422_1298_1_189 (nat_lit 9) (ec70422_1298_1_802 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164)) (ec70422_1298_1_996 n))) (ec70422_1298_1_804 n ec70422_1298_1_11 (ec70422_1298_1_323 n) ec70422_1298_1_272 (ec70422_1298_1_961 n)) (ec70422_1298_1_1088 n hn))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1298_1_800 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70422_1298_1_323 n)) (ec70422_1298_1_477 n) ec70422_1298_1_329 ec70422_1298_1_341 (ec70422_1298_1_805 n (ec70422_1298_1_323 n) ec70422_1298_1_253 (nat_lit 4) (ec70422_1298_1_802 n ec70422_1298_1_11 (ec70422_1298_1_323 n) ec70422_1298_1_272 (ec70422_1298_1_961 n))) (ec70422_1298_1_804 n ec70422_1298_1_49 (ec70422_1298_1_477 n) (ec70422_1298_1_480 n) (ec70422_1298_1_796 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec70422_1298_1_477 n) (ec70422_1298_1_323 n) Bool.false (nat_lit 4) (nat_lit 0) (ec70422_1298_1_496 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70422_1298_1_450 n) (ec70422_1298_1_477 n) (ec70422_1298_1_374 n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_761 n) ec70422_1298_1_236 Bool.true (nat_lit 34) (ec70422_1298_1_769 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_761 n)) (ec70422_1298_1_1006 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

omit [Fintype I] in
theorem ec70422_1298_1_1119 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_462 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_516) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_516 (ec70422_1298_1_462 n) (ec70422_1298_1_1057 n) (ec70422_1298_1_1103 n)

omit [Fintype I] in
theorem ec70422_1298_1_1120 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_462 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_516) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_516 (ec70422_1298_1_462 n) (ec70422_1298_1_1057 n) (ec70422_1298_1_1103 n)

omit [Fintype I] in
theorem ec70422_1298_1_1128 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (ec70422_1298_1_541 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_450 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_182 (ec70422_1298_1_827 n) (Nat.add ec70422_1298_1_518 ec70422_1298_1_451) (ec70422_1298_1_541 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1298_1_450 n)) ec70422_1298_1_202 (Nat.mul (nat_lit 2) ec70422_1298_1_273) (ec70422_1298_1_849 n (nat_lit 1) (ec70422_1298_1_541 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_1298_1_1018 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1298_1_850 n) (ec70422_1298_1_450 n) ec70422_1298_1_273 (nat_lit 2) (ec70422_1298_1_846 n ec70422_1298_1_7 (ec70422_1298_1_450 n) (ec70422_1298_1_558 n) (ec70422_1298_1_987 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec70422_1298_1_1114 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1135 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_425 ec70422_1298_1_673 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_462 n) ec70422_1298_1_425) (Nat.add ec70422_1298_1_811 ec70422_1298_1_673) :=
  fun (n : Real) ↦ ec70422_1298_1_1082 n (ec70422_1298_1_462 n) ec70422_1298_1_425 ec70422_1298_1_811 ec70422_1298_1_673 (ec70422_1298_1_1119 n)

omit [Fintype I] in
theorem ec70422_1298_1_1136 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_489 n) ec70422_1298_1_821 → @Eq.{1} Real (ec70422_1298_1_462 n) (ec70422_1298_1_489 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_810 ec70422_1298_1_821) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_462 n) (ec70422_1298_1_489 n) ec70422_1298_1_810 ec70422_1298_1_821 (ec70422_1298_1_1120 n)

omit [Fintype I] in
theorem ec70422_1298_1_1154 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_693 n) (Nat.add ec70422_1298_1_438 ec70422_1298_1_474) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1134 n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1298_1_693 n) ec70422_1298_1_449 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_693 n) ec70422_1298_1_411 (ec70422_1298_1_4 n) ec70422_1298_1_287 ec70422_1298_1_314 (ec70422_1298_1_682 n ec70422_1298_1_28 ec70422_1298_1_411 ec70422_1298_1_269 (ec70422_1298_1_933 n)) (ec70422_1298_1_680 n ec70422_1298_1_64 (ec70422_1298_1_4 n) ec70422_1298_1_531 (ec70422_1298_1_687 n)) (ec70422_1298_1_1064 n hn)))

omit [Fintype I] in
theorem ec70422_1298_1_1160 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1298_1_126 (ec70422_1298_1_68 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_176 (ec70422_1298_1_616 n) (Nat.add ec70422_1298_1_438 ec70422_1298_1_474) ec70422_1298_1_126 (ec70422_1298_1_68 n) ec70422_1298_1_254 (Nat.mul (nat_lit 512) ec70422_1298_1_309) (ec70422_1298_1_711 n ec70422_1298_1_69 ec70422_1298_1_161 (nat_lit 1173) (ec70422_1298_1_680 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec70422_1298_1_977 n))) (ec70422_1298_1_695 n (ec70422_1298_1_4 n) ec70422_1298_1_309 (nat_lit 512) (ec70422_1298_1_682 n ec70422_1298_1_64 (ec70422_1298_1_4 n) ec70422_1298_1_531 (ec70422_1298_1_687 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1298_1_1154 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1173 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_908 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_497) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_497 (ec70422_1298_1_908 n) (ec70422_1298_1_1049 n) (ec70422_1298_1_1147 n)

omit [Fintype I] in
theorem ec70422_1298_1_1174 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) (Nat.add ec70422_1298_1_282 ec70422_1298_1_358) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_671 n) ec70422_1298_1_126 (ec70422_1298_1_68 n) ec70422_1298_1_282 ec70422_1298_1_358 (ec70422_1298_1_690 n ec70422_1298_1_69 ec70422_1298_1_216 (nat_lit 1173) (ec70422_1298_1_666 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968)) (ec70422_1298_1_976 n))) (ec70422_1298_1_692 n (ec70422_1298_1_4 n) ec70422_1298_1_317 (nat_lit 512) (ec70422_1298_1_670 n ec70422_1298_1_45 (ec70422_1298_1_4 n) (ec70422_1298_1_524 n) (ec70422_1298_1_660 n))) (ec70422_1298_1_1160 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1175 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) (Nat.mul (Nat.succ (nat_lit 7)) ec70422_1298_1_468) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_685 n ec70422_1298_1_468 Bool.true (nat_lit 7) (ec70422_1298_1_1174 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1180 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) ec70422_1298_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) (Nat.add ec70422_1298_1_487 ec70422_1298_1_488) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1298_1_671 n) ec70422_1298_1_487 ec70422_1298_1_488 Bool.true Bool.false (ec70422_1298_1_1175 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1181 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec70422_1298_1_541 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec70422_1298_1_450 n)) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_90 (ec70422_1298_1_541 n) (ec70422_1298_1_450 n) (ec70422_1298_1_180 (ec70422_1298_1_824 n) (Nat.add ec70422_1298_1_343 ec70422_1298_1_635) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_541 n) (nat_lit 0) ec70422_1298_1_181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1298_1_847 n)) (ec70422_1298_1_851 n (nat_lit 1) (ec70422_1298_1_541 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1298_1_1017 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70422_1298_1_855 n ec70422_1298_1_343 ec70422_1298_1_635 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_847 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_450 n) (nat_lit 0) ec70422_1298_1_267 (ec70422_1298_1_854 n) (ec70422_1298_1_845 n ec70422_1298_1_26 (ec70422_1298_1_450 n) (ec70422_1298_1_559 n) (ec70422_1298_1_988 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1298_1_415 n)).1) (ec70422_1298_1_855 n ec70422_1298_1_362 ec70422_1298_1_512 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1298_1_847 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_152 (nat_lit 0) ec70422_1298_1_319 (ec70422_1298_1_854 n) (ec70422_1298_1_845 n ec70422_1298_1_41 ec70422_1298_1_152 (ec70422_1298_1_782 n) (ec70422_1298_1_842 n)) ec70422_1298_1_678) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1298_1_847 n) (ec70422_1298_1_508 n) (ec70422_1298_1_541 n) ec70422_1298_1_439 ec70422_1298_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70422_1298_1_847 n) (ec70422_1298_1_450 n) ec70422_1298_1_152 ec70422_1298_1_261 ec70422_1298_1_315 (ec70422_1298_1_851 n ec70422_1298_1_26 (ec70422_1298_1_450 n) (ec70422_1298_1_559 n) (ec70422_1298_1_988 n)) (ec70422_1298_1_851 n ec70422_1298_1_41 ec70422_1298_1_152 (ec70422_1298_1_782 n) (ec70422_1298_1_842 n))) (ec70422_1298_1_845 n (nat_lit 1) (ec70422_1298_1_541 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70422_1298_1_1017 n)) (ec70422_1298_1_471 n))))) (ec70422_1298_1_1128 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1184 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_671 n) (Nat.add ec70422_1298_1_487 ec70422_1298_1_488) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1180 n hn (ec70422_1298_1_685 n ec70422_1298_1_455 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_1298_1_671 n) (ec70422_1298_1_53 n) (ec70422_1298_1_402 n) ec70422_1298_1_351 ec70422_1298_1_265 (ec70422_1298_1_690 n (ec70422_1298_1_4 n) ec70422_1298_1_328 (nat_lit 8) (ec70422_1298_1_666 n ec70422_1298_1_45 (ec70422_1298_1_4 n) (ec70422_1298_1_524 n) (ec70422_1298_1_660 n))) (ec70422_1298_1_670 n ec70422_1298_1_19 (ec70422_1298_1_402 n) ec70422_1298_1_263 (ec70422_1298_1_931 n)) (ec70422_1298_1_306 n)))

omit [Fintype I] in
theorem ec70422_1298_1_1188 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_462 n) (ec70422_1298_1_489 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_810 ec70422_1298_1_821) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1136 n (ec70422_1298_1_1073 n ec70422_1298_1_556 (ec70422_1298_1_489 n) (ec70422_1298_1_1067 n) (ec70422_1298_1_1075 n))

omit [Fintype I] in
theorem ec70422_1298_1_1189 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_810 ec70422_1298_1_821) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1188 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1298_1_450 n) (ec70422_1298_1_477 n) (ec70422_1298_1_374 n))

omit [Fintype I] in
theorem ec70422_1298_1_1192 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_742 n) (ec70422_1298_1_736 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_814 ec70422_1298_1_815) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1111 n (ec70422_1298_1_1073 n ec70422_1298_1_550 (ec70422_1298_1_736 n) (ec70422_1298_1_1061 n) (ec70422_1298_1_1095 n))

omit [Fintype I] in
theorem ec70422_1298_1_1193 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_814 ec70422_1298_1_815) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1192 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec70422_1298_1_145 (ec70422_1298_1_551 n)).2.2.1

omit [Fintype I] in
theorem ec70422_1298_1_1199 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1298_1_126 (ec70422_1298_1_418 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55968) ec70422_1298_1_116 (ec70422_1298_1_602 n) (Nat.add ec70422_1298_1_487 ec70422_1298_1_488) ec70422_1298_1_126 (ec70422_1298_1_418 n) (Nat.mul (nat_lit 1173) ec70422_1298_1_192) (Nat.mul (nat_lit 64) ec70422_1298_1_290) (ec70422_1298_1_692 n ec70422_1298_1_69 ec70422_1298_1_192 (nat_lit 1173) (ec70422_1298_1_670 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968)) (ec70422_1298_1_976 n))) (ec70422_1298_1_690 n (ec70422_1298_1_402 n) ec70422_1298_1_290 (nat_lit 64) (ec70422_1298_1_666 n ec70422_1298_1_19 (ec70422_1298_1_402 n) ec70422_1298_1_263 (ec70422_1298_1_931 n))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec70422_1298_1_1184 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1201 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_546 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_484) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_484 (ec70422_1298_1_546 n) (ec70422_1298_1_1034 n) (ec70422_1298_1_1172 n)

omit [Fintype I] in
theorem ec70422_1298_1_1206 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_940) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_940 Bool.false (nat_lit 13107199) (ec70422_1298_1_1189 n)

omit [Fintype I] in
theorem ec70422_1298_1_1208 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_941) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_941 Bool.false (nat_lit 13107199) (ec70422_1298_1_1193 n)

omit [Fintype I] in
theorem ec70422_1298_1_1210 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.add ec70422_1298_1_339 ec70422_1298_1_391) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_839 n ec70422_1298_1_126 (ec70422_1298_1_418 n) ec70422_1298_1_339 ec70422_1298_1_391 (ec70422_1298_1_840 n ec70422_1298_1_69 ec70422_1298_1_283 (nat_lit 1173) (ec70422_1298_1_836 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) (ec70422_1298_1_1027 n))) (ec70422_1298_1_838 n (ec70422_1298_1_402 n) ec70422_1298_1_378 (nat_lit 64) (ec70422_1298_1_833 n ec70422_1298_1_115 (ec70422_1298_1_402 n) ec70422_1298_1_640 (ec70422_1298_1_832 n))) (ec70422_1298_1_1199 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1213 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.mul (Nat.succ (nat_lit 9)) ec70422_1298_1_506) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_841 n ec70422_1298_1_506 Bool.true (nat_lit 9) (ec70422_1298_1_1210 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1217 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) ec70422_1298_1_376 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.add ec70422_1298_1_527 ec70422_1298_1_376) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_837 n ec70422_1298_1_527 ec70422_1298_1_376 Bool.true Bool.true (ec70422_1298_1_1213 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1219 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_462 n) ec70422_1298_1_425) ec70422_1298_1_917 → @LE.le.{0} Real Real.instLE (ec70422_1298_1_546 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_462 n) ec70422_1298_1_425) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_801 ec70422_1298_1_917) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1083 n (ec70422_1298_1_546 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_462 n) ec70422_1298_1_425) ec70422_1298_1_801 ec70422_1298_1_917 (ec70422_1298_1_1201 n)

omit [Fintype I] in
theorem ec70422_1298_1_1227 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_927 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_942 ec70422_1298_1_927) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_942 ec70422_1298_1_927 Bool.false Bool.false (ec70422_1298_1_1206 n)

omit [Fintype I] in
theorem ec70422_1298_1_1228 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.add ec70422_1298_1_527 ec70422_1298_1_376) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1217 n hn (ec70422_1298_1_841 n ec70422_1298_1_340 Bool.true (nat_lit 81) (ec70422_1298_1_839 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_834 n)) (ec70422_1298_1_1033 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] in
theorem ec70422_1298_1_1230 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_999 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_943 ec70422_1298_1_999) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_943 ec70422_1298_1_999 Bool.false Bool.false (ec70422_1298_1_1208 n)

omit [Fintype I] in
theorem ec70422_1298_1_1236 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_902 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_446) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_446 (ec70422_1298_1_902 n) (ec70422_1298_1_1014 n) (ec70422_1298_1_1221 n)

omit [Fintype I] in
theorem ec70422_1298_1_1237 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_902 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_446) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_446 (ec70422_1298_1_902 n) (ec70422_1298_1_1014 n) (ec70422_1298_1_1221 n)

omit [Fintype I] in
theorem ec70422_1298_1_1242 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_908 n) ec70422_1298_1_806 → @Eq.{1} Real (ec70422_1298_1_902 n) (ec70422_1298_1_908 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_774 ec70422_1298_1_806) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_902 n) (ec70422_1298_1_908 n) ec70422_1298_1_774 ec70422_1298_1_806 (ec70422_1298_1_1237 n)

omit [Fintype I] in
theorem ec70422_1298_1_1244 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_404 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_419) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_419 (ec70422_1298_1_404 n) (ec70422_1298_1_1009 n) (ec70422_1298_1_1238 n)

omit [Fintype I] in
theorem ec70422_1298_1_1248 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_834 n) (Nat.add ec70422_1298_1_643 ec70422_1298_1_648) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_837 n ec70422_1298_1_643 ec70422_1298_1_648 Bool.true Bool.true (ec70422_1298_1_837 n ec70422_1298_1_386 ec70422_1298_1_507 Bool.false Bool.true (ec70422_1298_1_841 n ec70422_1298_1_355 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1298_1_834 n) ec70422_1298_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_310 (nat_lit 0) (ec70422_1298_1_836 n ec70422_1298_1_5 ec70422_1298_1_125 ec70422_1298_1_234 (ec70422_1298_1_1011 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1298_1_834 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70422_1298_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec70422_1298_1_841 n ec70422_1298_1_492 Bool.true (nat_lit 1663) (ec70422_1298_1_839 n ec70422_1298_1_429 ec70422_1298_1_148 ec70422_1298_1_382 ec70422_1298_1_335 (ec70422_1298_1_840 n ec70422_1298_1_408 ec70422_1298_1_357 (nat_lit 10) (ec70422_1298_1_836 n ec70422_1298_1_39 ec70422_1298_1_408 ec70422_1298_1_437 (ec70422_1298_1_985 n))) (ec70422_1298_1_838 n ec70422_1298_1_69 ec70422_1298_1_235 (nat_lit 7) (ec70422_1298_1_1033 n)) ec70422_1298_1_1059))) (ec70422_1298_1_1228 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1255 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_4 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_409) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_409 (ec70422_1298_1_4 n) (ec70422_1298_1_1004 n) (ec70422_1298_1_1245 n)

omit [Fintype I] in
theorem ec70422_1298_1_1256 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_4 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_409) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_409 (ec70422_1298_1_4 n) (ec70422_1298_1_1004 n) (ec70422_1298_1_1245 n)

omit [Fintype I] in
theorem ec70422_1298_1_1258 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1298_1_498 (ec70422_1298_1_402 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 118600) ec70422_1298_1_197 (ec70422_1298_1_813 n) (Nat.add ec70422_1298_1_643 ec70422_1298_1_648) ec70422_1298_1_498 (ec70422_1298_1_402 n) (Nat.add ec70422_1298_1_331 ec70422_1298_1_379) (ec70422_1298_1_226 ec70422_1298_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1298_1_834 n) ec70422_1298_1_125 ec70422_1298_1_431 ec70422_1298_1_331 ec70422_1298_1_379 (ec70422_1298_1_833 n ec70422_1298_1_5 ec70422_1298_1_125 ec70422_1298_1_234 (ec70422_1298_1_1011 n)) (ec70422_1298_1_838 n ec70422_1298_1_408 ec70422_1298_1_364 (nat_lit 26) (ec70422_1298_1_833 n ec70422_1298_1_39 ec70422_1298_1_408 ec70422_1298_1_437 (ec70422_1298_1_985 n)))) (ec70422_1298_1_836 n ec70422_1298_1_115 (ec70422_1298_1_402 n) ec70422_1298_1_640 (ec70422_1298_1_832 n)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec70422_1298_1_1248 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1260 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec70422_1298_1_4 n))) (Nat.mul (nat_lit 8) ec70422_1298_1_758) :=
  fun (n : Real) ↦ ec70422_1298_1_1081 n (ec70422_1298_1_4 n) ec70422_1298_1_758 (nat_lit 8) (ec70422_1298_1_1255 n)

omit [Fintype I] in
theorem ec70422_1298_1_1263 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (ec70422_1298_1_402 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_572 ec70422_1298_1_394) :=
  fun (n : Real) ↦ ec70422_1298_1_1073 n ec70422_1298_1_394 (ec70422_1298_1_402 n) (ec70422_1298_1_998 n) (ec70422_1298_1_1254 n)

omit [Fintype I] in
theorem ec70422_1298_1_1264 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1298_1_388 n) ec70422_1298_1_141 → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1298_1_388 n) ec70422_1298_1_141) (ec70422_1298_1_402 n) ec70422_1298_1_498 (ec70422_1298_1_46 (nat_lit 26) (ec70422_1298_1_388 n) ec70422_1298_1_69 (ec70422_1298_1_1065 n hn)) (ec70422_1298_1_1258 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1265 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real Real.instLT ec70422_1298_1_141 (ec70422_1298_1_388 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1298_1_388 n) ec70422_1298_1_141 (ec70422_1298_1_1264 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1268 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_402 n) ec70422_1298_1_753 → @Eq.{1} Real (ec70422_1298_1_402 n) (ec70422_1298_1_53 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_771 ec70422_1298_1_753) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1080 n (ec70422_1298_1_53 n) (ec70422_1298_1_402 n) ec70422_1298_1_771 ec70422_1298_1_753 (ec70422_1298_1_1260 n)

omit [Fintype I] in
theorem ec70422_1298_1_1270 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_388 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_384) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_384 (ec70422_1298_1_388 n) (ec70422_1298_1_989 n) (ec70422_1298_1_1261 n)

omit [Fintype I] in
theorem ec70422_1298_1_1278 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_404 n) ec70422_1298_1_770 → @Eq.{1} Real (ec70422_1298_1_404 n) (ec70422_1298_1_388 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_743 ec70422_1298_1_770) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1080 n (ec70422_1298_1_388 n) (ec70422_1298_1_404 n) ec70422_1298_1_743 ec70422_1298_1_770 (ec70422_1298_1_1270 n)

omit [Fintype I] in
theorem ec70422_1298_1_1282 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_302 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_361) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_361 (ec70422_1298_1_302 n) (ec70422_1298_1_978 n) (ec70422_1298_1_1272 n)

omit [Fintype I] in
theorem ec70422_1298_1_1287 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_4 n) ec70422_1298_1_760 → @Eq.{1} Real (ec70422_1298_1_302 n) (ec70422_1298_1_4 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_739 ec70422_1298_1_760) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_302 n) (ec70422_1298_1_4 n) ec70422_1298_1_739 ec70422_1298_1_760 (ec70422_1298_1_1282 n)

omit [Fintype I] in
theorem ec70422_1298_1_1289 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_347 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_336) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_336 (ec70422_1298_1_347 n) (ec70422_1298_1_965 n) (ec70422_1298_1_1281 n)

omit [Fintype I] in
theorem ec70422_1298_1_1293 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_388 n) ec70422_1298_1_747 → @LE.le.{0} Real Real.instLE (ec70422_1298_1_347 n) (ec70422_1298_1_388 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_714 ec70422_1298_1_747) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1083 n (ec70422_1298_1_347 n) (ec70422_1298_1_388 n) ec70422_1298_1_714 ec70422_1298_1_747 (ec70422_1298_1_1289 n)

omit [Fintype I] in
theorem ec70422_1298_1_1295 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70422_1298_1_895 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_231) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_231 (ec70422_1298_1_895 n) (ec70422_1298_1_823 n) (ec70422_1298_1_1290 n)

omit [Fintype I] in
theorem ec70422_1298_1_1297 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 ec70422_1298_1_194) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n ec70422_1298_1_194 ec70422_1298_1_408 (ec70422_1298_1_664 n) (ec70422_1298_1_1296 n)

omit [Fintype I] in
theorem ec70422_1298_1_1300 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_902 n) ec70422_1298_1_773 → @Eq.{1} Real (ec70422_1298_1_895 n) (ec70422_1298_1_902 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_658 ec70422_1298_1_773) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1076 n (ec70422_1298_1_895 n) (ec70422_1298_1_902 n) ec70422_1298_1_658 ec70422_1298_1_773 (ec70422_1298_1_1295 n)

omit [Fintype I] in
theorem ec70422_1298_1_1305 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec70422_1298_1_408)) (Nat.mul (nat_lit 100) ec70422_1298_1_654) :=
  fun (n : Real) ↦ ec70422_1298_1_1081 n ec70422_1298_1_408 ec70422_1298_1_654 (nat_lit 100) (ec70422_1298_1_1297 n)

omit [Fintype I] in
theorem ec70422_1298_1_1306 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70422_1298_1_408) (Nat.mul (nat_lit 1) ec70422_1298_1_646) :=
  fun (n : Real) ↦ ec70422_1298_1_1078 n ec70422_1298_1_408 ec70422_1298_1_646 (nat_lit 1) (ec70422_1298_1_1298 n)

omit [Fintype I] in
theorem ec70422_1298_1_1314 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) ec70422_1298_1_137 ec70422_1298_1_612 → @LT.lt.{0} Real Real.instLT ec70422_1298_1_423 ec70422_1298_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_667 ec70422_1298_1_612) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1079 n ec70422_1298_1_423 ec70422_1298_1_137 ec70422_1298_1_667 ec70422_1298_1_612 (ec70422_1298_1_1305 n)

omit [Fintype I] in
theorem ec70422_1298_1_1325 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_902 n) (ec70422_1298_1_908 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_774 ec70422_1298_1_806) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1242 n (ec70422_1298_1_1173 n)

omit [Fintype I] in
theorem ec70422_1298_1_1327 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759159314023200) ec70422_1298_1_572 (ec70422_1298_1_1069 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70422_1298_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_572 (nat_lit 1)) :=
  fun (n : Real) ↦ ec70422_1298_1_1072 n (nat_lit 1) ec70422_1298_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1759159314023200)) (ec70422_1298_1_1321 n)

omit [Fintype I] in
theorem ec70422_1298_1_1337 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec70422_1298_1_69) (Nat.mul (nat_lit 70) ec70422_1298_1_593) :=
  fun (n : Real) ↦ ec70422_1298_1_1085 n (nat_lit 70) (ec70422_1298_1_1328 n)

omit [Fintype I] in
theorem ec70422_1298_1_1338 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 67108864) ec70422_1298_1_69)) (Nat.mul (nat_lit 67108864) ec70422_1298_1_596) :=
  fun (n : Real) ↦ ec70422_1298_1_1081 n ec70422_1298_1_69 ec70422_1298_1_596 (nat_lit 67108864) (ec70422_1298_1_1327 n)

omit [Fintype I] in
theorem ec70422_1298_1_1340 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add (nat_lit 0) ec70422_1298_1_593) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1079 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1298_1_69 (nat_lit 0) ec70422_1298_1_593 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1298_1_1071 n)) (ec70422_1298_1_1328 n)

omit [Fintype I] in
theorem ec70422_1298_1_1341 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add (nat_lit 0) ec70422_1298_1_593) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1340 n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec70422_1298_1_1342 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (ec70422_1298_1_388 n) ec70422_1298_1_747 → @LT.lt.{0} Real Real.instLT ec70422_1298_1_141 (ec70422_1298_1_388 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_613 ec70422_1298_1_747) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1079 n ec70422_1298_1_141 (ec70422_1298_1_388 n) ec70422_1298_1_613 ec70422_1298_1_747 (ec70422_1298_1_1338 n)

omit [Fintype I] in
theorem ec70422_1298_1_1345 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 439789288161279)) ec70422_1298_1_607) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_607 Bool.true (nat_lit 439789288161279) (ec70422_1298_1_1341 n)

omit [Fintype I] in
theorem ec70422_1298_1_1346 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_774 ec70422_1298_1_806) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1325 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1298_1_896 n) (ec70422_1298_1_904 n) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec70422_1298_1_896 n) (ec70422_1298_1_903 n) (ec70422_1298_1_904 n) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec70422_1298_1_903 n) (ec70422_1298_1_896 n) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec70422_1298_1_896 n) (ec70422_1298_1_903 n) (ec70422_1298_1_1055 n))) (ec70422_1298_1_1094 n)))

omit [Fintype I] in
theorem ec70422_1298_1_1347 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_922) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_922 Bool.false (nat_lit 13107199) (ec70422_1298_1_1346 n)

omit [Fintype I] in
theorem ec70422_1298_1_1351 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1298_1_1071 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_462 n) ec70422_1298_1_425) (Nat.add ec70422_1298_1_811 ec70422_1298_1_673) :=
  fun (n : Real) ↦ ec70422_1298_1_1135 n (ec70422_1298_1_1306 n)

omit [Fintype I] in
theorem ec70422_1298_1_1355 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_404 n) (ec70422_1298_1_388 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_743 ec70422_1298_1_770) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1278 n (ec70422_1298_1_1244 n)

omit [Fintype I] in
theorem ec70422_1298_1_1356 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_743 ec70422_1298_1_770) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1355 n (ec70422_1298_1_392 n).2

omit [Fintype I] in
theorem ec70422_1298_1_1359 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_402 n) (ec70422_1298_1_53 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_771 ec70422_1298_1_753) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1268 n (ec70422_1298_1_1263 n)

omit [Fintype I] in
theorem ec70422_1298_1_1360 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_771 ec70422_1298_1_753) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1359 n (ec70422_1298_1_306 n)

omit [Fintype I] in
theorem ec70422_1298_1_1361 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_912) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_912 Bool.false (nat_lit 13107199) (ec70422_1298_1_1356 n)

omit [Fintype I] in
theorem ec70422_1298_1_1362 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 1638399)) ec70422_1298_1_913) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_913 Bool.false (nat_lit 1638399) (ec70422_1298_1_1360 n)

omit [Fintype I] in
theorem ec70422_1298_1_1363 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_910 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_915 ec70422_1298_1_910) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_915 ec70422_1298_1_910 Bool.false Bool.false (ec70422_1298_1_1361 n)

omit [Fintype I] in
theorem ec70422_1298_1_1364 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_895 n) (ec70422_1298_1_902 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_658 ec70422_1298_1_773) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1300 n (ec70422_1298_1_1236 n)

omit [Fintype I] in
theorem ec70422_1298_1_1365 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1298_1_302 n) (ec70422_1298_1_4 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_739 ec70422_1298_1_760) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1287 n (ec70422_1298_1_1256 n)

omit [Fintype I] in
theorem ec70422_1298_1_1366 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_658 ec70422_1298_1_773) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1364 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec70422_1298_1_893 n) (ec70422_1298_1_896 n) (ec70422_1298_1_877 n))

omit [Fintype I] in
theorem ec70422_1298_1_1367 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_739 ec70422_1298_1_760) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1365 n (ec70422_1298_1_1066 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1369 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_905) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_905 Bool.false (nat_lit 13107199) (ec70422_1298_1_1366 n)

omit [Fintype I] in
theorem ec70422_1298_1_1370 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_906) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1084 n ec70422_1298_1_906 Bool.false (nat_lit 13107199) (ec70422_1298_1_1367 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1371 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_631 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_911 ec70422_1298_1_631) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_911 ec70422_1298_1_631 Bool.false Bool.true (ec70422_1298_1_1370 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1372 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1298_1_347 n) (ec70422_1298_1_388 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_714 ec70422_1298_1_747) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1293 n (ec70422_1298_1_1271 n)

omit [Fintype I] in
theorem ec70422_1298_1_1373 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_714 ec70422_1298_1_747) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1372 n (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.L_le n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1374 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 199)) ec70422_1298_1_894) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1084 n ec70422_1298_1_894 Bool.false (nat_lit 199) (ec70422_1298_1_1373 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1375 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_898 ec70422_1298_1_916) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_898 ec70422_1298_1_916 Bool.false Bool.false (ec70422_1298_1_1374 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1376 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_942 ec70422_1298_1_927) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1227 n (ec70422_1298_1_1347 n)

omit [Fintype I] in
theorem ec70422_1298_1_1377 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (ec70422_1298_1_546 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70422_1298_1_462 n) ec70422_1298_1_425) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_801 ec70422_1298_1_917) Bool.false :=
  fun (n : Real) ↦ ec70422_1298_1_1219 n (ec70422_1298_1_1351 n)

omit [Fintype I] in
theorem ec70422_1298_1_1379 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT ec70422_1298_1_141 (ec70422_1298_1_388 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_613 ec70422_1298_1_747) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1342 n (ec70422_1298_1_1271 n)

omit [Fintype I] in
theorem ec70422_1298_1_1392 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT ec70422_1298_1_423 ec70422_1298_1_137 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_667 ec70422_1298_1_612) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1314 n (ec70422_1298_1_1337 n)

omit [Fintype I] in
theorem ec70422_1298_1_1393 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_667 ec70422_1298_1_612) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1392 n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit [Fintype I] in
theorem ec70422_1298_1_1395 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 393215)) ec70422_1298_1_858) Bool.true :=
  fun (n : Real) ↦ ec70422_1298_1_1084 n ec70422_1298_1_858 Bool.true (nat_lit 393215) (ec70422_1298_1_1393 n)

omit [Fintype I] in
theorem ec70422_1298_1_1396 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_983 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_866 ec70422_1298_1_983) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_866 ec70422_1298_1_983 Bool.true Bool.false (ec70422_1298_1_1395 n)

omit [Fintype I] in
theorem ec70422_1298_1_1399 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_801 ec70422_1298_1_917) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1377 n (ec70422_1298_1_1181 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1403 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 13107199)) ec70422_1298_1_962) Bool.false :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1084 n ec70422_1298_1_962 Bool.false (nat_lit 13107199) (ec70422_1298_1_1399 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1405 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_943 ec70422_1298_1_999) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1230 n (ec70422_1298_1_1376 n)

omit [Fintype I] in
theorem ec70422_1298_1_1408 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1002 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_955 ec70422_1298_1_1002) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_955 ec70422_1298_1_1002 Bool.false Bool.true (ec70422_1298_1_1407 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1411 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_613 ec70422_1298_1_747) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1379 n (ec70422_1298_1_1265 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1413 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.mul (Nat.succ (nat_lit 6553374)) ec70422_1298_1_879) Bool.true :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1084 n ec70422_1298_1_879 Bool.true (nat_lit 6553374) (ec70422_1298_1_1411 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1416 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_963 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_884 ec70422_1298_1_963) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_884 ec70422_1298_1_963 Bool.true Bool.false (ec70422_1298_1_1413 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1419 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_911 ec70422_1298_1_631) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1371 n hn (ec70422_1298_1_1345 n)

omit [Fintype I] in
theorem ec70422_1298_1_1420 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1007 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_949 ec70422_1298_1_1007) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_949 ec70422_1298_1_1007 Bool.true Bool.true (ec70422_1298_1_1419 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1421 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_915 ec70422_1298_1_910) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1363 n (ec70422_1298_1_1369 n)

omit [Fintype I] in
theorem ec70422_1298_1_1422 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_984 ec70422_1298_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1077 n ec70422_1298_1_984 ec70422_1298_1_1023 Bool.false Bool.false (ec70422_1298_1_1421 n)

omit [Fintype I] in
theorem ec70422_1298_1_1423 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_898 ec70422_1298_1_916) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1375 n hn (ec70422_1298_1_1362 n)

omit [Fintype I] in
theorem ec70422_1298_1_1428 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_884 ec70422_1298_1_963) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1416 n hn (ec70422_1298_1_1403 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1429 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_866 ec70422_1298_1_983) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1396 n (ec70422_1298_1_1423 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1431 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_984 ec70422_1298_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) ↦ ec70422_1298_1_1422 n (ec70422_1298_1_1405 n)

omit [Fintype I] in
theorem ec70422_1298_1_1432 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_955 ec70422_1298_1_1002) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1408 n hn (ec70422_1298_1_1428 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1433 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_949 ec70422_1298_1_1007) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1420 n hn (ec70422_1298_1_1429 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1434 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_1028 ec70422_1298_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_1028 ec70422_1298_1_1054 Bool.true Bool.false (ec70422_1298_1_1433 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1435 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_1028 ec70422_1298_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1434 n hn (ec70422_1298_1_1431 n)

omit [Fintype I] in
theorem ec70422_1298_1_1436 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) ec70422_1298_1_1086 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1298_1_1071 n) (Nat.add ec70422_1298_1_1070 ec70422_1298_1_1086) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1298_1_1077 n ec70422_1298_1_1070 ec70422_1298_1_1086 Bool.true Bool.true (ec70422_1298_1_1435 n hn)

omit [Fintype I] in
theorem ec70422_1298_1_1439 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → Not (@LE.le.{0} Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n)) → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1917644) ec70422_1298_1_505 (ec70422_1298_1_1032 n) (Nat.add ec70422_1298_1_1052 ec70422_1298_1_1068) (ec70422_1298_1_1427 n hn (ec70422_1298_1_1404 n hn (ec70422_1298_1_1357 n hn (ec70422_1298_1_1326 n (ec70422_1298_1_1353 n hn (ec70422_1298_1_1041 n ec70422_1298_1_921 Bool.false (nat_lit 6399) (ec70422_1298_1_1301 n (ec70422_1298_1_90 (ec70422_1298_1_388 n) (ec70422_1298_1_736 n) (ec70422_1298_1_1065 n hn) (ec70422_1298_1_1335 n (ec70422_1298_1_1436 n hn (ec70422_1298_1_1077 n ec70422_1298_1_1051 ec70422_1298_1_1060 Bool.true Bool.true (ec70422_1298_1_1425 n (ec70422_1298_1_1077 n ec70422_1298_1_907 ec70422_1298_1_1005 Bool.true Bool.true (ec70422_1298_1_1084 n ec70422_1298_1_901 Bool.true (nat_lit 13107199) (ec70422_1298_1_1368 n (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec70422_1298_1_393 n) (ec70422_1298_1_893 n) (ec70422_1298_1_1437 n h) (ec70422_1298_1_399 n)))) (ec70422_1298_1_1430 n))) (ec70422_1298_1_1077 n ec70422_1298_1_1030 ec70422_1298_1_1026 Bool.false Bool.true (ec70422_1298_1_1389 n hn (ec70422_1298_1_1077 n ec70422_1298_1_975 ec70422_1298_1_968 Bool.false Bool.false (ec70422_1298_1_1084 n ec70422_1298_1_972 Bool.false (nat_lit 13107199) (ec70422_1298_1_1339 n ((ec70422_1298_1_897 n).2.2.2.2.1 (ec70422_1298_1_1438 n h)))) (ec70422_1298_1_1084 n ec70422_1298_1_967 Bool.false (nat_lit 13107199) (ec70422_1298_1_1358 n ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec70422_1298_1_347 n) (ec70422_1298_1_541 n)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1298_1_723 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1298_1_723 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1298_1_904 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1298_1_723 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_733 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1298_1_904 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1298_1_897 n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1298_1_731 n) (ec70422_1298_1_733 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70422_1298_1_679 n)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec70422_1298_1_731 n) (ec70422_1298_1_733 n) (ec70422_1298_1_594 n)))) (ec70422_1298_1_1438 n h)))))))) (ec70422_1298_1_1432 n hn))))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma clearing_le (hn : 10 ≤ n) :
    ((generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊ : ℕ) : ℝ) ≤ exp (n ^ 8) := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec70422_1298_1_893 n) (ec70422_1298_1_393 n)) (ec70422_1298_1_1439 n hn))

omit [Fintype I] in
theorem ec70422_1646_1_7 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.generatorBound (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) n)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.fractionDegreeBound (@Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) n)))) (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.clearing_le n hn

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_67

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_99 :
    Nat :=
  ec70422_1646_1_98 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_109 :
    Nat :=
  ec70422_1646_1_86 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_112 :
    Nat :=
  ec70422_1646_1_90 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_113 :
    Nat :=
  ec70422_1646_1_97 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70422_1646_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_123

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) ec70422_1646_1_101

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_167 :
    Nat :=
  ec70422_1646_1_143 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_168 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_112

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_171 :
    Nat :=
  ec70422_1646_1_145 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_175 :
    Nat :=
  Nat.mul (nat_lit 594) ec70422_1646_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_178 :
    Nat :=
  ec70422_1646_1_130 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_180 :
    Nat :=
  ec70422_1646_1_90 ec70422_1646_1_1

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_185 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_191 :
    Nat :=
  ec70422_1646_1_86 ec70422_1646_1_8

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_195 :
    Nat :=
  Nat.mul (nat_lit 69) ec70422_1646_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_158

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_158

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_213 :
    Nat :=
  ec70422_1646_1_198 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_214 :
    Nat :=
  ec70422_1646_1_146 ec70422_1646_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_221 :
    Nat :=
  Nat.mul (nat_lit 100) ec70422_1646_1_180

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_222 :
    Nat :=
  ec70422_1646_1_201 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_224 :
    Nat :=
  ec70422_1646_1_130 ec70422_1646_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_230 :
    Nat :=
  ec70422_1646_1_143 ec70422_1646_1_35

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_238 :
    Nat :=
  ec70422_1646_1_145 ec70422_1646_1_13

omit [Fintype I] in
theorem ec70422_1646_1_240 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec70422_1646_1_38 (ec70422_1646_1_88 K) ec70422_1646_1_38 (ec70422_1646_1_88 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec70422_1646_1_38 (ec70422_1646_1_88 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_243 :
    Nat :=
  Nat.mul (nat_lit 256) ec70422_1646_1_191

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_258 :
    Nat :=
  ec70422_1646_1_40 ec70422_1646_1_185

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_261 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec70422_1646_1_168

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_265 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1646_1_224

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_266 :
    Nat :=
  Nat.mul (nat_lit 7) ec70422_1646_1_213

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_271 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1646_1_222

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_276 :
    Nat :=
  ec70422_1646_1_143 ec70422_1646_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_279 :
    Nat :=
  ec70422_1646_1_198 ec70422_1646_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_280 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1646_1_213

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_289 :
    Nat :=
  ec70422_1646_1_145 ec70422_1646_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_290 :
    Nat :=
  Nat.mul (nat_lit 2) ec70422_1646_1_214

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_295 :
    Nat :=
  ec70422_1646_1_201 ec70422_1646_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_298 :
    Nat :=
  ec70422_1646_1_146 ec70422_1646_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_299 :
    Nat :=
  ec70422_1646_1_130 ec70422_1646_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_310 :
    Nat :=
  ec70422_1646_1_198 ec70422_1646_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_316 :
    Nat :=
  Nat.add ec70422_1646_1_295 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_318 :
    Nat :=
  ec70422_1646_1_201 ec70422_1646_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_323 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8145)) ec70422_1646_1_280

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_325 :
    Nat :=
  ec70422_1646_1_198 ec70422_1646_1_101

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_331 :
    Nat :=
  Nat.mul (nat_lit 64) ec70422_1646_1_310

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_333 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1646_1_318

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 79)) ec70422_1646_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_350 :
    Nat :=
  Nat.mul (nat_lit 8) ec70422_1646_1_325

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_383 :
    Nat :=
  Nat.add ec70422_1646_1_175 ec70422_1646_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_384 :
    Nat :=
  Nat.add ec70422_1646_1_195 ec70422_1646_1_221

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_395 :
    Nat :=
  Nat.add ec70422_1646_1_167 ec70422_1646_1_290

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_404 :
    Nat :=
  Nat.add ec70422_1646_1_265 ec70422_1646_1_171

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_420 :
    Nat :=
  Nat.add ec70422_1646_1_230 ec70422_1646_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_421 :
    Nat :=
  Nat.add ec70422_1646_1_289 ec70422_1646_1_238

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_451 :
    Nat :=
  ec70422_1646_1_26 ec70422_1646_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_485 :
    Nat :=
  Nat.add ec70422_1646_1_333 ec70422_1646_1_266

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_508 :
    Nat :=
  Nat.add ec70422_1646_1_271 ec70422_1646_1_350

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_524 :
    Nat :=
  ec70422_1646_1_31 ec70422_1646_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_533 :
    Nat :=
  Nat.add ec70422_1646_1_178 ec70422_1646_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_561 :
    Nat :=
  ec70422_1646_1_10 ec70422_1646_1_508

omit [Fintype I] in
theorem ec70422_1646_1_592 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_114 d) :=
  ec70422_1646_1_152 ec70422_1646_1_466

omit [Fintype I] in
theorem ec70422_1646_1_593 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_114 d) :=
  ec70422_1646_1_186 ec70422_1646_1_466

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_596 :
    Nat :=
  ec70422_1646_1_26 ec70422_1646_1_533

omit [Fintype I] in
theorem ec70422_1646_1_606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_597 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_1646_1_597

omit [Fintype I] in
theorem ec70422_1646_1_611 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_597 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_597 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_597 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_1646_1_597

omit [Fintype I] in
theorem ec70422_1646_1_629 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543 ec70422_1646_1_79 ec70422_1646_1_543 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543

omit [Fintype I] in
theorem ec70422_1646_1_632 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543

omit [Fintype I] in
theorem ec70422_1646_1_636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_79 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543

omit [Fintype I] in
theorem ec70422_1646_1_653 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579 ec70422_1646_1_67 ec70422_1646_1_579 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579

omit [Fintype I] in
theorem ec70422_1646_1_656 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579

omit [Fintype I] in
theorem ec70422_1646_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_735 :
    Nat :=
  Nat.add ec70422_1646_1_561 ec70422_1646_1_323

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_747 :
    Nat :=
  Nat.add ec70422_1646_1_341 ec70422_1646_1_524

omit [Fintype I] in
theorem ec70422_1646_1_748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652

omit [Fintype I] in
theorem ec70422_1646_1_750 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652

omit [Fintype I] in
theorem ec70422_1646_1_751 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652

omit [Fintype I] in
theorem ec70422_1646_1_756 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 433408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 433408) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)

omit [Fintype I] in
theorem ec70422_1646_1_762 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 433408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 433408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_108 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)

omit [Fintype I] in
theorem ec70422_1646_1_765 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 433408) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 433408) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 433408) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_108 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n)

omit [Fintype I] in
theorem ec70422_1646_1_768 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) d t :=
  fun (n : Real) ↦ ec70422_1646_1_176 (ec70422_1646_1_689 n)

omit [Fintype I] in
theorem ec70422_1646_1_772 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_116 d) :=
  fun (n : Real) ↦ ec70422_1646_1_160 (ec70422_1646_1_689 n)

omit [Fintype I] in
theorem ec70422_1646_1_778 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_116 d) :=
  fun (n : Real) ↦ ec70422_1646_1_172 (ec70422_1646_1_689 n)

omit [Fintype I] in
theorem ec70422_1646_1_781 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694

omit [Fintype I] in
theorem ec70422_1646_1_786 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_116 d) :=
  ec70422_1646_1_160 ec70422_1646_1_696

omit [Fintype I] in
theorem ec70422_1646_1_787 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 ec70422_1646_1_116 ec70422_1646_1_696 :=
  ec70422_1646_1_181 ec70422_1646_1_696

omit [Fintype I] in
theorem ec70422_1646_1_789 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 ec70422_1646_1_111 ec70422_1646_1_694 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694

omit [Fintype I] in
theorem ec70422_1646_1_790 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 d t :=
  ec70422_1646_1_176 ec70422_1646_1_696

omit [Fintype I] in
theorem ec70422_1646_1_792 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_116 d) :=
  ec70422_1646_1_172 ec70422_1646_1_696

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec70422_1646_1_173 ec70422_1646_1_696

omit [Fintype I] in
theorem ec70422_1646_1_797 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_798 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694

omit [Fintype I] in
theorem ec70422_1646_1_800 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693

omit [Fintype I] in
theorem ec70422_1646_1_801 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_804 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693

omit [Fintype I] in
theorem ec70422_1646_1_805 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694

omit [Fintype I] in
theorem ec70422_1646_1_806 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693

omit [Fintype I] in
theorem ec70422_1646_1_808 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_804 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_804 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_804

omit [Fintype I] in
theorem ec70422_1646_1_809 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_804 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_804 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_804

omit [Fintype I] in
theorem ec70422_1646_1_811 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_798 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_798 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_798

omit [Fintype I] in
theorem ec70422_1646_1_812 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_804 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70422_1646_1_804 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_1646_1_804

omit [Fintype I] in
theorem ec70422_1646_1_813 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_794 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_794 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70422_1646_1_794

omit [Fintype I] in
theorem ec70422_1646_1_815 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_798 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_798 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_798

omit [Fintype I] in
theorem ec70422_1646_1_816 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_794 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70422_1646_1_794 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_1646_1_794

omit [Fintype I] in
theorem ec70422_1646_1_925 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_158 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_926 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)

omit [Fintype I] in
theorem ec70422_1646_1_928 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_158 d) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)

omit [Fintype I] in
theorem ec70422_1646_1_931 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) d t :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)

omit [Fintype I] in
theorem ec70422_1646_1_933 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) ec70422_1646_1_158 (ec70422_1646_1_890 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n)

omit [Fintype I] in
theorem ec70422_1646_1_937 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_926 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_926 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_926 n)

omit [Fintype I] in
theorem ec70422_1646_1_938 :
    ∀ (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_926 n)

omit [Fintype I] in
theorem ec70422_1646_1_939 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_926 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_926 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_926 n)

omit [Fintype I] in
theorem ec70422_1646_1_940 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_926 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_926 n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.add k l) Bool.true :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_926 n)

omit [Fintype I] in
theorem ec70422_1646_1_941 :
    ∀ (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_926 n) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_926 n)

omit [Fintype I] in
theorem ec70422_1646_1_972 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 ec70422_1646_1_59 ec70422_1646_1_343 :=
  ec70422_1646_1_595 ec70422_1646_1_59 ec70422_1646_1_44 ec70422_1646_1_343 ec70422_1646_1_594

omit [Fintype I] in
theorem ec70422_1646_1_991 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_117 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_992 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_993 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_114 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_152 (ec70422_1646_1_966 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_994 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1646_1_117 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_996 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) d t :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_159 (ec70422_1646_1_966 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_997 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_998 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) d t :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_999 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1646_1_114 d) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_186 (ec70422_1646_1_966 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1000 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_197 (ec70422_1646_1_966 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1001 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_157 (ec70422_1646_1_966 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1004 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1001 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_1001 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1005 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_992 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_992 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_992 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1006 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1001 n I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1001 n I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1001 n I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1001 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1008 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1001 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_1001 n I ec_h0) y l → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1001 n I ec_h0) (Nat.add k l) Bool.false :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_1001 n I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit [Fintype I] in
theorem ec70422_1646_1_1013 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543 ec70422_1646_1_8 ec70422_1646_1_434 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec70422_1646_1_79 ec70422_1646_1_543 ec70422_1646_1_8 ec70422_1646_1_44 ec70422_1646_1_434 ec70422_1646_1_629

omit [Fintype I] in
theorem ec70422_1646_1_1025 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579 ec70422_1646_1_1 ec70422_1646_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec70422_1646_1_67 ec70422_1646_1_579 ec70422_1646_1_1 ec70422_1646_1_388 ec70422_1646_1_205 ec70422_1646_1_653

omit [Fintype I] in
theorem ec70422_1646_1_1054 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 ec70422_1646_1_121 ec70422_1646_1_476 :=
  ec70422_1646_1_751 ec70422_1646_1_121 ec70422_1646_1_44 ec70422_1646_1_476 ec70422_1646_1_755

omit [Fintype I] in
theorem ec70422_1646_1_1057 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) ec70422_1646_1_51 (ec70422_1646_1_555 n) :=
  fun (n : Real) ↦ ec70422_1646_1_756 n ec70422_1646_1_51 (ec70422_1646_1_12 n) (ec70422_1646_1_555 n) (ec70422_1646_1_753 n)

omit [Fintype I] in
theorem ec70422_1646_1_1060 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) ec70422_1646_1_77 (ec70422_1646_1_361 n) :=
  fun (n : Real) ↦ ec70422_1646_1_768 n ec70422_1646_1_77 ec70422_1646_1_390 (ec70422_1646_1_361 n) (ec70422_1646_1_767 n)

omit [Fintype I] in
theorem ec70422_1646_1_1062 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 ec70422_1646_1_466 ec70422_1646_1_20 ec70422_1646_1_153 :=
  ec70422_1646_1_595 ec70422_1646_1_20 ec70422_1646_1_46 ec70422_1646_1_153 ec70422_1646_1_972

omit [Fintype I] in
theorem ec70422_1646_1_1066 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 ec70422_1646_1_54 ec70422_1646_1_569 :=
  ec70422_1646_1_806 ec70422_1646_1_54 ec70422_1646_1_44 ec70422_1646_1_569 ec70422_1646_1_791

omit [Fintype I] in
theorem ec70422_1646_1_1067 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 ec70422_1646_1_77 ec70422_1646_1_563 :=
  ec70422_1646_1_790 ec70422_1646_1_77 ec70422_1646_1_43 ec70422_1646_1_563 ec70422_1646_1_787

omit [Fintype I] in
theorem ec70422_1646_1_1069 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 ec70422_1646_1_70 ec70422_1646_1_566 :=
  ec70422_1646_1_805 ec70422_1646_1_70 ec70422_1646_1_46 ec70422_1646_1_566 ec70422_1646_1_789

omit [Fintype I] in
theorem ec70422_1646_1_1120 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 (ec70422_1646_1_689 n) ec70422_1646_1_22 ec70422_1646_1_235 :=
  fun (n : Real) ↦ ec70422_1646_1_768 n ec70422_1646_1_22 (ec70422_1646_1_12 n) ec70422_1646_1_235 (ec70422_1646_1_1060 n)

omit [Fintype I] in
theorem ec70422_1646_1_1125 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 ec70422_1646_1_53 ec70422_1646_1_374 :=
  ec70422_1646_1_751 ec70422_1646_1_53 ec70422_1646_1_46 ec70422_1646_1_374 ec70422_1646_1_1054

omit [Fintype I] in
theorem ec70422_1646_1_1127 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 433408) ec70422_1646_1_108 (ec70422_1646_1_675 n) ec70422_1646_1_27 ec70422_1646_1_239 :=
  fun (n : Real) ↦ ec70422_1646_1_756 n ec70422_1646_1_27 (ec70422_1646_1_375 n) ec70422_1646_1_239 (ec70422_1646_1_1057 n)

omit [Fintype I] in
theorem ec70422_1646_1_1134 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70422_1646_1_127 ec70422_1646_1_693 ec70422_1646_1_18 ec70422_1646_1_208 :=
  ec70422_1646_1_806 ec70422_1646_1_18 ec70422_1646_1_388 ec70422_1646_1_208 ec70422_1646_1_1066

omit [Fintype I] in
theorem ec70422_1646_1_1135 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70422_1646_1_111 ec70422_1646_1_694 ec70422_1646_1_28 ec70422_1646_1_225 :=
  ec70422_1646_1_805 ec70422_1646_1_28 ec70422_1646_1_388 ec70422_1646_1_225 ec70422_1646_1_1069

omit [Fintype I] in
theorem ec70422_1646_1_1136 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1646_1_116 ec70422_1646_1_696 ec70422_1646_1_22 ec70422_1646_1_235 :=
  ec70422_1646_1_790 ec70422_1646_1_22 ec70422_1646_1_390 ec70422_1646_1_235 ec70422_1646_1_1067

omit [Fintype I] in
theorem ec70422_1646_1_1138 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) ec70422_1646_1_101 ec70422_1646_1_730 :=
  fun (n : Real) ↦ ec70422_1646_1_931 n ec70422_1646_1_101 (ec70422_1646_1_375 n) ec70422_1646_1_730 (ec70422_1646_1_933 n)

omit [Fintype I] in
theorem ec70422_1646_1_1151 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec70422_1646_1_189 ec70422_1646_1_652 ec70422_1646_1_30 ec70422_1646_1_234 :=
  ec70422_1646_1_751 ec70422_1646_1_30 ec70422_1646_1_43 ec70422_1646_1_234 ec70422_1646_1_1125

omit [Fintype I] in
theorem ec70422_1646_1_1153 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) ec70422_1646_1_52 (ec70422_1646_1_831 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_998 n I ec_h0 ec70422_1646_1_52 (ec70422_1646_1_496 n) (ec70422_1646_1_831 n I ec_h0) (ec70422_1646_1_997 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1155 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) ec70422_1646_1_59 (ec70422_1646_1_826 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_996 n I ec_h0 ec70422_1646_1_59 (ec70422_1646_1_496 n) (ec70422_1646_1_826 n I ec_h0) (ec70422_1646_1_1000 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1172 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) ec70422_1646_1_68 ec70422_1646_1_414 :=
  fun (n : Real) ↦ ec70422_1646_1_931 n ec70422_1646_1_68 ec70422_1646_1_388 ec70422_1646_1_414 (ec70422_1646_1_1138 n)

omit [Fintype I] in
theorem ec70422_1646_1_1206 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1646_1_114 (ec70422_1646_1_966 n I ec_h0) ec70422_1646_1_20 (ec70422_1646_1_713 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_996 n I ec_h0 ec70422_1646_1_20 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_713 n I ec_h0) (ec70422_1646_1_1155 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1207 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) ec70422_1646_1_13 (ec70422_1646_1_712 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_998 n I ec_h0 ec70422_1646_1_13 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_712 n I ec_h0) (ec70422_1646_1_1153 n I ec_h0)

omit [Fintype I] in
theorem ec70422_1646_1_1213 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68040) ec70422_1646_1_158 (ec70422_1646_1_890 n) ec70422_1646_1_33 ec70422_1646_1_242 :=
  fun (n : Real) ↦ ec70422_1646_1_931 n ec70422_1646_1_33 ec70422_1646_1_133 ec70422_1646_1_242 (ec70422_1646_1_1172 n)

omit [Fintype I] in
theorem ec70422_1646_1_1785 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) ec70422_1646_1_52 (ec70422_1646_1_831 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1153 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1787 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_997 n I ec_h0

omit [Fintype I] in
theorem ec70422_1646_1_1791 :
    ∀ (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_992 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70422_1646_1_992 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_1005 n I ec_h0

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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
theorem ec48127_5092_1_866 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 (Nat.add ec48127_5092_1_463 ec48127_5092_1_715) (Bool.or Bool.true Bool.true) :=
  ec48127_5092_1_590 ec48127_5092_1_463 ec48127_5092_1_715 Bool.true Bool.true (ec48127_5092_1_594 ec48127_5092_1_440 Bool.true (nat_lit 12799) (ec48127_5092_1_589 ec48127_5092_1_145 ec48127_5092_1_93 ec48127_5092_1_312 ec48127_5092_1_357 (ec48127_5092_1_660 (nat_lit 69) ec48127_5092_1_813) (ec48127_5092_1_592 ec48127_5092_1_41 ec48127_5092_1_346 (nat_lit 100) (ec48127_5092_1_584 ec48127_5092_1_73 ec48127_5092_1_41 ec48127_5092_1_380 ec48127_5092_1_749)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 (Nat.add ec48127_5092_1_413 ec48127_5092_1_424) ec48127_5092_1_145 ec48127_5092_1_93 (Nat.mul (nat_lit 69) ec48127_5092_1_187) (Nat.mul (nat_lit 100) ec48127_5092_1_323) (ec48127_5092_1_611 ec48127_5092_1_84 ec48127_5092_1_187 (nat_lit 69) (ec48127_5092_1_597 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec48127_5092_1_793)) (ec48127_5092_1_613 ec48127_5092_1_41 ec48127_5092_1_323 (nat_lit 100) (ec48127_5092_1_596 ec48127_5092_1_47 ec48127_5092_1_41 ec48127_5092_1_486 ec48127_5092_1_603)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_5092_1_606 ec48127_5092_1_413 ec48127_5092_1_424 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_606 ec48127_5092_1_145 ec48127_5092_1_394 ec48127_5092_1_228 ec48127_5092_1_319 (ec48127_5092_1_613 ec48127_5092_1_84 ec48127_5092_1_204 (nat_lit 69) (ec48127_5092_1_596 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec48127_5092_1_793)) (ec48127_5092_1_611 ec48127_5092_1_384 ec48127_5092_1_229 (nat_lit 100) (ec48127_5092_1_597 ec48127_5092_1_18 ec48127_5092_1_384 ec48127_5092_1_248 ec48127_5092_1_758)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_5092_1_606 ec48127_5092_1_407 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_5092_1_606 ec48127_5092_1_384 ec48127_5092_1_41 ec48127_5092_1_254 ec48127_5092_1_296 (ec48127_5092_1_596 ec48127_5092_1_18 ec48127_5092_1_384 ec48127_5092_1_248 ec48127_5092_1_758) (ec48127_5092_1_597 ec48127_5092_1_47 ec48127_5092_1_41 ec48127_5092_1_486 ec48127_5092_1_603) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec48127_5092_1_590 ec48127_5092_1_476 ec48127_5092_1_559 Bool.true Bool.false (ec48127_5092_1_594 ec48127_5092_1_457 Bool.true (nat_lit 99) (ec48127_5092_1_589 ec48127_5092_1_153 ec48127_5092_1_95 ec48127_5092_1_324 ec48127_5092_1_373 (ec48127_5092_1_660 (nat_lit 20493) ec48127_5092_1_813) (ec48127_5092_1_592 ec48127_5092_1_45 ec48127_5092_1_362 (nat_lit 1280) (ec48127_5092_1_584 ec48127_5092_1_114 ec48127_5092_1_45 ec48127_5092_1_441 ec48127_5092_1_587)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 (Nat.add ec48127_5092_1_433 ec48127_5092_1_434) ec48127_5092_1_153 ec48127_5092_1_95 (Nat.mul (nat_lit 20493) ec48127_5092_1_189) (Nat.mul (nat_lit 1280) ec48127_5092_1_280) (ec48127_5092_1_525 ec48127_5092_1_84 ec48127_5092_1_189 (nat_lit 20493) (ec48127_5092_1_514 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec48127_5092_1_761)) (ec48127_5092_1_520 ec48127_5092_1_45 ec48127_5092_1_280 (nat_lit 1280) (ec48127_5092_1_518 ec48127_5092_1_22 ec48127_5092_1_45 ec48127_5092_1_264 ec48127_5092_1_729)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_5092_1_519 ec48127_5092_1_433 ec48127_5092_1_434 Bool.true Bool.false (ec48127_5092_1_523 ec48127_5092_1_421 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_519 ec48127_5092_1_153 ec48127_5092_1_90 ec48127_5092_1_242 ec48127_5092_1_336 (ec48127_5092_1_520 ec48127_5092_1_84 ec48127_5092_1_177 (nat_lit 20493) (ec48127_5092_1_518 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec48127_5092_1_761)) (ec48127_5092_1_525 ec48127_5092_1_42 ec48127_5092_1_325 (nat_lit 12800) (ec48127_5092_1_514 ec48127_5092_1_62 ec48127_5092_1_42 ec48127_5092_1_378 ec48127_5092_1_517)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 (Nat.add ec48127_5092_1_425 ec48127_5092_1_446) ec48127_5092_1_153 ec48127_5092_1_90 (Nat.mul (nat_lit 20493) ec48127_5092_1_171) (Nat.mul (nat_lit 12800) ec48127_5092_1_301) (ec48127_5092_1_612 ec48127_5092_1_84 ec48127_5092_1_171 (nat_lit 20493) (ec48127_5092_1_600 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec48127_5092_1_792)) (ec48127_5092_1_610 ec48127_5092_1_42 ec48127_5092_1_301 (nat_lit 12800) (ec48127_5092_1_598 ec48127_5092_1_60 ec48127_5092_1_42 ec48127_5092_1_487 ec48127_5092_1_602)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_5092_1_605 ec48127_5092_1_425 ec48127_5092_1_446 Bool.true Bool.false (ec48127_5092_1_609 ec48127_5092_1_410 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_605 ec48127_5092_1_145 ec48127_5092_1_394 ec48127_5092_1_252 ec48127_5092_1_299 (ec48127_5092_1_610 ec48127_5092_1_84 ec48127_5092_1_176 (nat_lit 69) (ec48127_5092_1_598 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec48127_5092_1_792)) (ec48127_5092_1_612 ec48127_5092_1_384 ec48127_5092_1_238 (nat_lit 100) (ec48127_5092_1_600 ec48127_5092_1_24 ec48127_5092_1_384 ec48127_5092_1_253 ec48127_5092_1_757)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec48127_5092_1_609 ec48127_5092_1_432 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec48127_5092_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec48127_5092_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_5092_1_42) ec48127_5092_1_304 ec48127_5092_1_343 (ec48127_5092_1_610 ec48127_5092_1_384 ec48127_5092_1_266 (nat_lit 594) (ec48127_5092_1_598 ec48127_5092_1_24 ec48127_5092_1_384 ec48127_5092_1_253 ec48127_5092_1_757)) (ec48127_5092_1_612 ec48127_5092_1_42 ec48127_5092_1_303 (nat_lit 256) (ec48127_5092_1_600 ec48127_5092_1_60 ec48127_5092_1_42 ec48127_5092_1_487 ec48127_5092_1_602)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec48127_5092_1_523 ec48127_5092_1_420 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_5092_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_5092_1_42) ec48127_5092_1_45 ec48127_5092_1_338 ec48127_5092_1_260 (ec48127_5092_1_520 ec48127_5092_1_42 ec48127_5092_1_307 (nat_lit 10) (ec48127_5092_1_518 ec48127_5092_1_62 ec48127_5092_1_42 ec48127_5092_1_378 ec48127_5092_1_517)) (ec48127_5092_1_514 ec48127_5092_1_22 ec48127_5092_1_45 ec48127_5092_1_264 ec48127_5092_1_729) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec48127_5092_1_594 ec48127_5092_1_548 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_5092_1_87 ec48127_5092_1_45) ec48127_5092_1_44 ec48127_5092_1_472 ec48127_5092_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec48127_5092_1_585 ec48127_5092_1_87 ec48127_5092_1_45 ec48127_5092_1_361 ec48127_5092_1_355 (ec48127_5092_1_593 ec48127_5092_1_41 ec48127_5092_1_332 (nat_lit 10) (ec48127_5092_1_581 ec48127_5092_1_73 ec48127_5092_1_41 ec48127_5092_1_380 ec48127_5092_1_749)) (ec48127_5092_1_581 ec48127_5092_1_114 ec48127_5092_1_45 ec48127_5092_1_441 ec48127_5092_1_587)) (ec48127_5092_1_584 ec48127_5092_1_11 ec48127_5092_1_44 ec48127_5092_1_224 ec48127_5092_1_788) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit g in
theorem ec48127_5092_1_876 :
    @LT.lt.{0} Real Real.instLT ec48127_5092_1_144 ec48127_5092_1_91 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 (Nat.add ec48127_5092_1_463 ec48127_5092_1_715) ec48127_5092_1_144 ec48127_5092_1_91 (Nat.mul (nat_lit 5865) ec48127_5092_1_256) (Nat.mul (nat_lit 256) ec48127_5092_1_298) (ec48127_5092_1_592 ec48127_5092_1_84 ec48127_5092_1_256 (nat_lit 5865) (ec48127_5092_1_584 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec48127_5092_1_804)) (ec48127_5092_1_593 ec48127_5092_1_44 ec48127_5092_1_298 (nat_lit 256) (ec48127_5092_1_581 ec48127_5092_1_11 ec48127_5092_1_44 ec48127_5092_1_224 ec48127_5092_1_788)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec48127_5092_1_866

omit g in
theorem ec48127_5092_1_885 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_670 (Nat.add ec48127_5092_1_239 ec48127_5092_1_342) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_670 ec48127_5092_1_144 ec48127_5092_1_91 ec48127_5092_1_239 ec48127_5092_1_342 (ec48127_5092_1_674 ec48127_5092_1_84 ec48127_5092_1_181 (nat_lit 5865) (ec48127_5092_1_672 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec48127_5092_1_808)) (ec48127_5092_1_677 ec48127_5092_1_44 ec48127_5092_1_322 (nat_lit 256) (ec48127_5092_1_669 ec48127_5092_1_56 ec48127_5092_1_44 ec48127_5092_1_579 ec48127_5092_1_673)) ec48127_5092_1_876

omit g in
theorem ec48127_5092_1_886 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_670 ec48127_5092_1_423 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_670 (Nat.add ec48127_5092_1_419 ec48127_5092_1_423) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_5092_1_670 ec48127_5092_1_419 ec48127_5092_1_423 Bool.true Bool.false ec48127_5092_1_885

omit g in
theorem ec48127_5092_1_894 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_670 (Nat.add ec48127_5092_1_419 ec48127_5092_1_423) (Bool.or Bool.true Bool.false) :=
  ec48127_5092_1_886 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_5092_1_670 ec48127_5092_1_409 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_5092_1_670 ec48127_5092_1_44 ec48127_5092_1_499 ec48127_5092_1_297 ec48127_5092_1_279 (ec48127_5092_1_672 ec48127_5092_1_56 ec48127_5092_1_44 ec48127_5092_1_579 ec48127_5092_1_673) (ec48127_5092_1_669 ec48127_5092_1_16 ec48127_5092_1_499 ec48127_5092_1_231 ec48127_5092_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec48127_5092_1_477 Bool.false (nat_lit 10000000000) (nat_lit 1) ec48127_5092_1_429)))

omit g in
theorem ec48127_5092_1_896 :
    @LT.lt.{0} Real Real.instLT ec48127_5092_1_144 ec48127_5092_1_509 :=
  ec48127_5092_1_200 ec48127_5092_1_650 ec48127_5092_1_595 ec48127_5092_1_144 ec48127_5092_1_509 ec48127_5092_1_249 ec48127_5092_1_326 (ec48127_5092_1_677 ec48127_5092_1_84 ec48127_5092_1_212 (nat_lit 5865) (ec48127_5092_1_669 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec48127_5092_1_808)) (ec48127_5092_1_674 ec48127_5092_1_499 ec48127_5092_1_278 (nat_lit 256) (ec48127_5092_1_672 ec48127_5092_1_16 ec48127_5092_1_499 ec48127_5092_1_231 ec48127_5092_1_783)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec48127_5092_1_894

omit g in
theorem ec48127_5092_1_898 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_658 B) (Nat.add ec48127_5092_1_239 ec48127_5092_1_342) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_658 B) ec48127_5092_1_144 ec48127_5092_1_509 ec48127_5092_1_239 ec48127_5092_1_342 (ec48127_5092_1_667 B ec48127_5092_1_84 ec48127_5092_1_181 (nat_lit 5865) (ec48127_5092_1_661 B (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_5092_1_802 B))) (ec48127_5092_1_671 B ec48127_5092_1_499 ec48127_5092_1_322 (nat_lit 256) (ec48127_5092_1_666 B ec48127_5092_1_56 ec48127_5092_1_499 (ec48127_5092_1_377 B) (ec48127_5092_1_662 B))) ec48127_5092_1_896

omit g in
theorem ec48127_5092_1_899 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_658 B) ec48127_5092_1_423 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_658 B) (Nat.add ec48127_5092_1_419 ec48127_5092_1_423) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_658 B) ec48127_5092_1_419 ec48127_5092_1_423 Bool.true Bool.false (ec48127_5092_1_898 B)

omit g in
theorem ec48127_5092_1_907 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_658 B) (Nat.add ec48127_5092_1_419 ec48127_5092_1_423) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_899 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_658 B) ec48127_5092_1_409 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_658 B) ec48127_5092_1_499 (ec48127_5092_1_2 B) ec48127_5092_1_297 ec48127_5092_1_279 (ec48127_5092_1_661 B ec48127_5092_1_56 ec48127_5092_1_499 (ec48127_5092_1_377 B) (ec48127_5092_1_662 B)) (ec48127_5092_1_666 B ec48127_5092_1_16 (ec48127_5092_1_2 B) ec48127_5092_1_231 (ec48127_5092_1_781 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec48127_5092_1_477 B (ec48127_5092_1_58 B K H g) ec48127_5092_1_846)))

omit g in
theorem ec48127_5092_1_911 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_5092_1_144 (ec48127_5092_1_76 B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_200 (ec48127_5092_1_647 B) ec48127_5092_1_595 ec48127_5092_1_144 (ec48127_5092_1_76 B) ec48127_5092_1_249 ec48127_5092_1_326 (ec48127_5092_1_671 B ec48127_5092_1_84 ec48127_5092_1_212 (nat_lit 5865) (ec48127_5092_1_666 B (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_5092_1_802 B))) (ec48127_5092_1_667 B (ec48127_5092_1_2 B) ec48127_5092_1_278 (nat_lit 256) (ec48127_5092_1_661 B ec48127_5092_1_16 (ec48127_5092_1_2 B) ec48127_5092_1_231 (ec48127_5092_1_781 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_907 B K H g)

omit g in
theorem ec48127_5092_1_913 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_490 B K) (Nat.add ec48127_5092_1_239 ec48127_5092_1_342) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_490 B K) ec48127_5092_1_144 (ec48127_5092_1_76 B) ec48127_5092_1_239 ec48127_5092_1_342 (ec48127_5092_1_508 B K ec48127_5092_1_84 ec48127_5092_1_181 (nat_lit 5865) (ec48127_5092_1_489 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_5092_1_753 B K))) (ec48127_5092_1_500 B K (ec48127_5092_1_2 B) ec48127_5092_1_322 (nat_lit 256) (ec48127_5092_1_491 B K ec48127_5092_1_56 (ec48127_5092_1_2 B) (ec48127_5092_1_371 K) (ec48127_5092_1_497 B K))) (ec48127_5092_1_911 B K H g)

omit g in
theorem ec48127_5092_1_915 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_490 B K) ec48127_5092_1_423 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_490 B K) (Nat.add ec48127_5092_1_419 ec48127_5092_1_423) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_490 B K) ec48127_5092_1_419 ec48127_5092_1_423 Bool.true Bool.false (ec48127_5092_1_913 B K H g)

omit g in
theorem ec48127_5092_1_916 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add ec48127_5092_1_317 ec48127_5092_1_375) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_656 B K (ec48127_5092_1_76 B) ec48127_5092_1_317 ec48127_5092_1_375 (ec48127_5092_1_817 B K) (ec48127_5092_1_632 B K (ec48127_5092_1_2 B) ec48127_5092_1_356 (nat_lit 256) (ec48127_5092_1_626 B K ec48127_5092_1_98 (ec48127_5092_1_2 B) (ec48127_5092_1_485 B K) (ec48127_5092_1_625 B K))) (ec48127_5092_1_911 B K H g)

omit g in
theorem ec48127_5092_1_917 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.mul (Nat.succ (nat_lit 255)) ec48127_5092_1_454) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_630 B K ec48127_5092_1_454 Bool.true (nat_lit 255) (ec48127_5092_1_916 B K H g)

omit g in
theorem ec48127_5092_1_918 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) ec48127_5092_1_553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add ec48127_5092_1_478 ec48127_5092_1_553) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_628 B K ec48127_5092_1_478 ec48127_5092_1_553 Bool.true Bool.false (ec48127_5092_1_917 B K H g)

omit g in
theorem ec48127_5092_1_927 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_490 B K) (Nat.add ec48127_5092_1_419 ec48127_5092_1_423) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_915 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_490 B K) ec48127_5092_1_409 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_490 B K) (ec48127_5092_1_2 B) (ec48127_5092_1_17 K) ec48127_5092_1_297 ec48127_5092_1_279 (ec48127_5092_1_489 B K ec48127_5092_1_56 (ec48127_5092_1_2 B) (ec48127_5092_1_371 K) (ec48127_5092_1_497 B K)) (ec48127_5092_1_491 B K ec48127_5092_1_16 (ec48127_5092_1_17 K) ec48127_5092_1_231 (ec48127_5092_1_724 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false B K (ec48127_5092_1_51 B K H g) (ec48127_5092_1_848 B K H g))))

omit g in
theorem ec48127_5092_1_930 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_5092_1_144 (ec48127_5092_1_63 K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_200 (ec48127_5092_1_428 B K) ec48127_5092_1_595 ec48127_5092_1_144 (ec48127_5092_1_63 K) ec48127_5092_1_249 ec48127_5092_1_326 (ec48127_5092_1_500 B K ec48127_5092_1_84 ec48127_5092_1_212 (nat_lit 5865) (ec48127_5092_1_491 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec48127_5092_1_753 B K))) (ec48127_5092_1_508 B K (ec48127_5092_1_17 K) ec48127_5092_1_278 (nat_lit 256) (ec48127_5092_1_489 B K ec48127_5092_1_16 (ec48127_5092_1_17 K) ec48127_5092_1_231 (ec48127_5092_1_724 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_927 B K H g)

omit g in
theorem ec48127_5092_1_934 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add ec48127_5092_1_317 ec48127_5092_1_360) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_656 B K (ec48127_5092_1_63 K) ec48127_5092_1_317 ec48127_5092_1_360 (ec48127_5092_1_817 B K) (ec48127_5092_1_632 B K (ec48127_5092_1_17 K) ec48127_5092_1_340 (nat_lit 256) (ec48127_5092_1_626 B K ec48127_5092_1_70 (ec48127_5092_1_17 K) (ec48127_5092_1_422 B K) (ec48127_5092_1_760 B K))) (ec48127_5092_1_930 B K H g)

omit g in
theorem ec48127_5092_1_935 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.mul (Nat.succ (nat_lit 255)) ec48127_5092_1_436) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_630 B K ec48127_5092_1_436 Bool.true (nat_lit 255) (ec48127_5092_1_934 B K H g)

omit g in
theorem ec48127_5092_1_936 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) ec48127_5092_1_712 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add ec48127_5092_1_461 ec48127_5092_1_712) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_628 B K ec48127_5092_1_461 ec48127_5092_1_712 Bool.true Bool.true (ec48127_5092_1_935 B K H g)

omit g in
theorem ec48127_5092_1_938 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add ec48127_5092_1_478 ec48127_5092_1_553) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_918 B K H g (ec48127_5092_1_630 B K ec48127_5092_1_544 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_5092_1_622 B K) (ec48127_5092_1_113 B K) (ec48127_5092_1_262 B K) ec48127_5092_1_456 ec48127_5092_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_5092_1_622 B K) (ec48127_5092_1_17 K) (ec48127_5092_1_2 B) ec48127_5092_1_335 ec48127_5092_1_352 (ec48127_5092_1_624 B K ec48127_5092_1_70 (ec48127_5092_1_17 K) (ec48127_5092_1_422 B K) (ec48127_5092_1_760 B K)) (ec48127_5092_1_624 B K ec48127_5092_1_98 (ec48127_5092_1_2 B) (ec48127_5092_1_485 B K) (ec48127_5092_1_625 B K))) (ec48127_5092_1_626 B K ec48127_5092_1_7 (ec48127_5092_1_262 B K) ec48127_5092_1_258 (ec48127_5092_1_795 B K)) (ec48127_5092_1_852 B K H g)))

omit g in
theorem ec48127_5092_1_962 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add ec48127_5092_1_461 ec48127_5092_1_712) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_936 B K H g (ec48127_5092_1_938 B K H g)

omit g in
theorem ec48127_5092_1_964 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_5092_1_144 (ec48127_5092_1_308 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) (Nat.add ec48127_5092_1_461 ec48127_5092_1_712) ec48127_5092_1_144 (ec48127_5092_1_308 B K) (Nat.mul (nat_lit 5865) ec48127_5092_1_273) (Nat.mul (nat_lit 128) ec48127_5092_1_292) (ec48127_5092_1_632 B K ec48127_5092_1_84 ec48127_5092_1_273 (nat_lit 5865) (ec48127_5092_1_626 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12797952)) (ec48127_5092_1_810 B K))) (ec48127_5092_1_629 B K (ec48127_5092_1_262 B K) ec48127_5092_1_292 (nat_lit 128) (ec48127_5092_1_624 B K ec48127_5092_1_7 (ec48127_5092_1_262 B K) ec48127_5092_1_258 (ec48127_5092_1_795 B K))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_962 B K H g)

omit g in
theorem ec48127_5092_1_965 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) (Nat.add ec48127_5092_1_251 ec48127_5092_1_334) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_571 B K ec48127_5092_1_144 (ec48127_5092_1_308 B K) ec48127_5092_1_251 ec48127_5092_1_334 (ec48127_5092_1_568 B K ec48127_5092_1_84 ec48127_5092_1_190 (nat_lit 5865) (ec48127_5092_1_561 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1571029504)) (ec48127_5092_1_787 B K))) (ec48127_5092_1_569 B K (ec48127_5092_1_262 B K) ec48127_5092_1_300 (nat_lit 128) (ec48127_5092_1_560 B K ec48127_5092_1_79 (ec48127_5092_1_262 B K) (ec48127_5092_1_411 B K) (ec48127_5092_1_562 B K))) (ec48127_5092_1_964 B K H g)

omit g in
theorem ec48127_5092_1_966 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) (Nat.mul (Nat.succ (nat_lit 65535)) ec48127_5092_1_418) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_573 B K ec48127_5092_1_418 Bool.true (nat_lit 65535) (ec48127_5092_1_965 B K H g)

omit g in
theorem ec48127_5092_1_967 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) ec48127_5092_1_527 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) (Nat.add ec48127_5092_1_435 ec48127_5092_1_527) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_564 B K) ec48127_5092_1_435 ec48127_5092_1_527 Bool.true Bool.true (ec48127_5092_1_966 B K H g)

omit g in
theorem ec48127_5092_1_968 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) (Nat.add ec48127_5092_1_435 ec48127_5092_1_527) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_967 B K H g (ec48127_5092_1_573 B K ec48127_5092_1_503 Bool.true (nat_lit 127) (ec48127_5092_1_571 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_262 B K)) (ec48127_5092_1_216 B K ec48127_5092_1_136) ec48127_5092_1_339 ec48127_5092_1_392 (ec48127_5092_1_568 B K (ec48127_5092_1_262 B K) ec48127_5092_1_318 (nat_lit 65536) (ec48127_5092_1_561 B K ec48127_5092_1_79 (ec48127_5092_1_262 B K) (ec48127_5092_1_411 B K) (ec48127_5092_1_562 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_564 B K) (ec48127_5092_1_198 B K) ec48127_5092_1_136 ec48127_5092_1_244 ec48127_5092_1_223 (ec48127_5092_1_560 B K ec48127_5092_1_27 (ec48127_5092_1_198 B K) ec48127_5092_1_243 (ec48127_5092_1_744 B K)) (ec48127_5092_1_654 B K (nat_lit 1048576) (ec48127_5092_1_800 B K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_5092_1_198 B K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_198 B K) (ec48127_5092_1_851 B K H g)))))

omit g in
theorem ec48127_5092_1_969 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_5092_1_150 (ec48127_5092_1_198 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) (Nat.add ec48127_5092_1_435 ec48127_5092_1_527) ec48127_5092_1_150 (ec48127_5092_1_198 B K) (Nat.mul (nat_lit 1954304) ec48127_5092_1_197) (ec48127_5092_1_132 ec48127_5092_1_27) (ec48127_5092_1_654 B K (nat_lit 1954304) (ec48127_5092_1_800 B K)) (ec48127_5092_1_561 B K ec48127_5092_1_27 (ec48127_5092_1_198 B K) ec48127_5092_1_243 (ec48127_5092_1_744 B K)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_968 B K H g)

omit g in
theorem ec48127_5092_1_970 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_449 B K) (Nat.add ec48127_5092_1_193 ec48127_5092_1_209) Bool.true :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_455 B K ec48127_5092_1_150 (ec48127_5092_1_198 B K) ec48127_5092_1_193 ec48127_5092_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_449 B K) ec48127_5092_1_84 ec48127_5092_1_118 (nat_lit 1954304) (ec48127_5092_1_451 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817220)) (ec48127_5092_1_711 B K))) (ec48127_5092_1_448 B K ec48127_5092_1_8 (ec48127_5092_1_198 B K) ec48127_5092_1_267 (ec48127_5092_1_452 B K)) (ec48127_5092_1_969 B K H g)

omit g in
theorem ec48127_5092_1_971 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_449 B K) ec48127_5092_1_289 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_449 B K) (Nat.add ec48127_5092_1_369 ec48127_5092_1_289) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_449 B K) ec48127_5092_1_369 ec48127_5092_1_289 Bool.true Bool.true (ec48127_5092_1_970 B K H g)

omit g in
theorem ec48127_5092_1_972 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_449 B K) (Nat.add ec48127_5092_1_369 ec48127_5092_1_289) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_971 B K H g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_449 B K) ec48127_5092_1_192 Bool.true (nat_lit 1954302) (ec48127_5092_1_455 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 (nat_lit 0) ec48127_5092_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_5092_1_449 B K)) (ec48127_5092_1_735 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit g in
theorem ec48127_5092_1_973 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE ec48127_5092_1_84 (ec48127_5092_1_198 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K) (Nat.add ec48127_5092_1_369 ec48127_5092_1_289) ec48127_5092_1_84 (ec48127_5092_1_198 B K) ec48127_5092_1_109 (ec48127_5092_1_86 ec48127_5092_1_8) (ec48127_5092_1_735 B K) (ec48127_5092_1_451 B K ec48127_5092_1_8 (ec48127_5092_1_198 B K) ec48127_5092_1_267 (ec48127_5092_1_452 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec48127_5092_1_972 B K H g)

omit g in
theorem ec48127_5092_1_974 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_644 B K) (Nat.add ec48127_5092_1_202 ec48127_5092_1_246) Bool.false :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_644 B K) ec48127_5092_1_84 (ec48127_5092_1_198 B K) ec48127_5092_1_202 ec48127_5092_1_246 (ec48127_5092_1_639 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_5092_1_798 B K)) (ec48127_5092_1_797 B K) (ec48127_5092_1_973 B K H g)

omit g in
theorem ec48127_5092_1_976 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_644 B K) (Nat.add ec48127_5092_1_471 ec48127_5092_1_382) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_644 B K) ec48127_5092_1_471 ec48127_5092_1_382 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_5092_1_644 B K) (ec48127_5092_1_387 B K) (ec48127_5092_1_349 B K) ec48127_5092_1_291 ec48127_5092_1_383 (ec48127_5092_1_639 B K ec48127_5092_1_50 (ec48127_5092_1_387 B K) (ec48127_5092_1_408 B K) (ec48127_5092_1_642 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_644 B K) (ec48127_5092_1_198 B K) ec48127_5092_1_84 ec48127_5092_1_246 ec48127_5092_1_199 (ec48127_5092_1_797 B K) (ec48127_5092_1_636 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_5092_1_798 B K))) (ec48127_5092_1_351 B K)) (ec48127_5092_1_974 B K H g)

omit g in
theorem ec48127_5092_1_977 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_5092_1_387 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_5092_1_198 B K)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_178 (ec48127_5092_1_577 B K) (Nat.add ec48127_5092_1_471 ec48127_5092_1_382) (ec48127_5092_1_387 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_5092_1_198 B K)) ec48127_5092_1_313 (Nat.mul (nat_lit 2) ec48127_5092_1_265) (ec48127_5092_1_636 B K ec48127_5092_1_50 (ec48127_5092_1_387 B K) (ec48127_5092_1_408 B K) (ec48127_5092_1_642 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_644 B K) (ec48127_5092_1_198 B K) ec48127_5092_1_265 (nat_lit 2) (ec48127_5092_1_639 B K ec48127_5092_1_10 (ec48127_5092_1_198 B K) ec48127_5092_1_274 (ec48127_5092_1_777 B K))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_5092_1_976 B K H g)

omit g in
theorem ec48127_5092_1_980 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec48127_5092_1_387 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec48127_5092_1_198 B K)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_96 (ec48127_5092_1_387 B K) (ec48127_5092_1_198 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) (Nat.add ec48127_5092_1_320 ec48127_5092_1_542) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_387 B K) (nat_lit 0) (ec48127_5092_1_128 ec48127_5092_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_5092_1_635 B K)) (ec48127_5092_1_640 B K ec48127_5092_1_69 (ec48127_5092_1_387 B K) (ec48127_5092_1_404 B K) (ec48127_5092_1_637 B K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_645 B K ec48127_5092_1_320 ec48127_5092_1_542 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_635 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_198 B K) (nat_lit 0) ec48127_5092_1_234 (ec48127_5092_1_646 B K) (ec48127_5092_1_638 B K ec48127_5092_1_25 (ec48127_5092_1_198 B K) ec48127_5092_1_233 (ec48127_5092_1_776 B K)) (ec48127_5092_1_851 B K H g)) (ec48127_5092_1_645 B K ec48127_5092_1_259 ec48127_5092_1_470 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_635 B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 (nat_lit 0) ec48127_5092_1_194 (ec48127_5092_1_646 B K) (ec48127_5092_1_638 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec48127_5092_1_796 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_5092_1_635 B K) (ec48127_5092_1_349 B K) (ec48127_5092_1_387 B K) ec48127_5092_1_386 ec48127_5092_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_5092_1_635 B K) (ec48127_5092_1_198 B K) ec48127_5092_1_84 ec48127_5092_1_250 ec48127_5092_1_174 (ec48127_5092_1_640 B K ec48127_5092_1_25 (ec48127_5092_1_198 B K) ec48127_5092_1_233 (ec48127_5092_1_776 B K)) (ec48127_5092_1_640 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec48127_5092_1_796 B K))) (ec48127_5092_1_638 B K ec48127_5092_1_69 (ec48127_5092_1_387 B K) (ec48127_5092_1_404 B K) (ec48127_5092_1_637 B K)) (ec48127_5092_1_351 B K))))) (ec48127_5092_1_977 B K H g)

omit g in
theorem ec48127_5092_1_981 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_567 ec48127_5092_1_718) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_932 B K H a (ec48127_5092_1_980 B K H g)

omit g in
theorem ec48127_5092_1_982 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec48127_5092_1_745) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_745 Bool.false (nat_lit 107374182399) (ec48127_5092_1_981 B K H a g)

omit g in
theorem ec48127_5092_1_983 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_498 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_747 ec48127_5092_1_498) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_747 ec48127_5092_1_498 Bool.false Bool.true (ec48127_5092_1_982 B K H a g)

omit g in
theorem ec48127_5092_1_984 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_747 ec48127_5092_1_498) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_983 B K H a g (ec48127_5092_1_895 B K H a)

omit g in
theorem ec48127_5092_1_985 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_751 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_778 ec48127_5092_1_751) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_778 ec48127_5092_1_751 Bool.true Bool.true (ec48127_5092_1_984 B K H a g)

omit g in
theorem ec48127_5092_1_988 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_778 ec48127_5092_1_751) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_985 B K H a g (ec48127_5092_1_963 B K H a)

omit g in
theorem ec48127_5092_1_989 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_814 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_811 ec48127_5092_1_814) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_811 ec48127_5092_1_814 Bool.true Bool.true (ec48127_5092_1_988 B K H a g)

omit g in
theorem ec48127_5092_1_1017 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K)) → False :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) (Nat.add ec48127_5092_1_841 ec48127_5092_1_845) (ec48127_5092_1_1000 B K H a ec48127_5092_1_841 ec48127_5092_1_845 Bool.true Bool.true (ec48127_5092_1_989 B K H a g (ec48127_5092_1_961 B K H a g (ec48127_5092_1_910 B K H a (ec48127_5092_1_998 B K H a ec48127_5092_1_726 Bool.true (nat_lit 107374182399) (ec48127_5092_1_872 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec48127_5092_1_30 K) (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_1015 B K H a h) (ec48127_5092_1_35 K))))))) (ec48127_5092_1_987 B K H a g (ec48127_5092_1_1000 B K H a ec48127_5092_1_806 ec48127_5092_1_790 Bool.false Bool.true (ec48127_5092_1_901 B K H a g (ec48127_5092_1_998 B K H a ec48127_5092_1_750 Bool.false (nat_lit 107374182399) (ec48127_5092_1_914 B K H a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec48127_5092_1_388 B K H a) (ec48127_5092_1_387 B K)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_1001 B K H a) (ec48127_5092_1_379 ec48127_5092_1_286) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_996 B K H a) (nat_lit 0) ec48127_5092_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_5092_1_1014 B K H a)) (ec48127_5092_1_1006 B K H a) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_1003 B K H a ec48127_5092_1_286 Bool.true Bool.true (ec48127_5092_1_1016 B K H a g h) (ec48127_5092_1_991 B K H a (nat_lit 42949672891279474686) (ec48127_5092_1_1011 B K H a)))))))) (ec48127_5092_1_952 B K H a g (ec48127_5092_1_998 B K H a ec48127_5092_1_746 Bool.false (nat_lit 107374182399) (ec48127_5092_1_928 B K H a (ec48127_5092_1_96 (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_996 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_30 K) (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_160 K) (ec48127_5092_1_1015 B K H a h)) (ec48127_5092_1_178 (ec48127_5092_1_756 B K H a) (Nat.add ec48127_5092_1_468 ec48127_5092_1_399) (ec48127_5092_1_1004 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_5092_1_996 B K H a)) ec48127_5092_1_246 (Nat.mul (nat_lit 2) ec48127_5092_1_291) (ec48127_5092_1_1002 B K H a ec48127_5092_1_10 (ec48127_5092_1_1004 B K H a) ec48127_5092_1_274 (ec48127_5092_1_1005 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_1013 B K H a) (ec48127_5092_1_996 B K H a) ec48127_5092_1_291 (nat_lit 2) (ec48127_5092_1_993 B K H a ec48127_5092_1_50 (ec48127_5092_1_996 B K H a) (ec48127_5092_1_720 B K H a) (ec48127_5092_1_764 B K H a))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_1013 B K H a) ec48127_5092_1_468 ec48127_5092_1_399 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_5092_1_1013 B K H a) (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_1010 B K H a) ec48127_5092_1_265 ec48127_5092_1_390 (ec48127_5092_1_993 B K H a ec48127_5092_1_10 (ec48127_5092_1_1004 B K H a) ec48127_5092_1_274 (ec48127_5092_1_1005 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_1013 B K H a) (ec48127_5092_1_996 B K H a) ec48127_5092_1_84 ec48127_5092_1_313 ec48127_5092_1_199 (ec48127_5092_1_995 B K H a) (ec48127_5092_1_1002 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_5092_1_1008 B K H a))) (ec48127_5092_1_994 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_1013 B K H a) ec48127_5092_1_84 (ec48127_5092_1_996 B K H a) ec48127_5092_1_202 ec48127_5092_1_313 (ec48127_5092_1_993 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_5092_1_1008 B K H a)) (ec48127_5092_1_995 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 171798691565117898752) ec48127_5092_1_77 (ec48127_5092_1_1001 B K H a) (ec48127_5092_1_379 ec48127_5092_1_285) ec48127_5092_1_84 (ec48127_5092_1_996 B K H a) ec48127_5092_1_124 ec48127_5092_1_191 (ec48127_5092_1_805 B K H a) (ec48127_5092_1_1006 B K H a) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec48127_5092_1_1003 B K H a ec48127_5092_1_285 Bool.true Bool.true (ec48127_5092_1_1016 B K H a g h) (ec48127_5092_1_991 B K H a (nat_lit 42949672891279474685) (ec48127_5092_1_1011 B K H a)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_5092_1_1018 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K)) (ec48127_5092_1_1017 B K H a g)

omit g in
theorem ec48127_5092_1_1019 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_695 B K H a) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (by (try delta Preorder.toLE Real.instPreorder Nat.iterate instOfNatNat); exact (ec48127_5092_1_1018 B K H a g))

omit g in
theorem ec48127_5092_1_1020 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_330 (ec48127_5092_1_263 B K H a) (ec48127_5092_1_387 B K)) ec48127_5092_1_284) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_330 (ec48127_5092_1_263 B K H a) (ec48127_5092_1_387 B K)) ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_695 B K H a) (ec48127_5092_1_175 K)) ((by (try delta AddCommMonoid.toAddMonoid Real.instAddCommMonoid); exact (@ec48127_5092_1_15 (ec48127_5092_1_37 (ec48127_5092_1_31 (@NSMul.toSMul.{0} Real (@AddMonoid.toNSMul.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec48127_5092_1_101)))) (ec48127_5092_1_263 B K H a) (ec48127_5092_1_387 B K)) (ec48127_5092_1_617 B K H a) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 _a ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@nsmul_eq_mul.{0} Real ec48127_5092_1_26 (ec48127_5092_1_263 B K H a) (ec48127_5092_1_387 B K))))) (ec48127_5092_1_1019 B K H a g)

omit g in
theorem ec48127_5092_1_1021 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_572 B K H a) ec48127_5092_1_284) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_572 B K H a) ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_330 (ec48127_5092_1_263 B K H a) (ec48127_5092_1_387 B K)) ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_572 B K H a) ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_330 (ec48127_5092_1_263 B K H a) (ec48127_5092_1_387 B K)) ec48127_5092_1_284) (ec48127_5092_1_175 K))) (@ec48127_5092_1_21 (ec48127_5092_1_353 B K H a) (ec48127_5092_1_263 B K H a) (fun (_a : Nat) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_330 _a (ec48127_5092_1_387 B K)) ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@Finset.card_univ.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (ec48127_5092_1_49 B K H a)))) (ec48127_5092_1_1020 B K H a g)

omit g in
theorem ec48127_5092_1_1022 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_649 B K H a) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_649 B K H a) (ec48127_5092_1_175 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_572 B K H a) ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_649 B K H a) (ec48127_5092_1_175 K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_572 B K H a) ec48127_5092_1_284) (ec48127_5092_1_175 K))) (@ec48127_5092_1_15 (ec48127_5092_1_540 B K H a) (ec48127_5092_1_572 B K H a) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 _a ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@Finset.sum_const.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) Real (ec48127_5092_1_240 B K H a) Real.instAddCommMonoid (ec48127_5092_1_387 B K)))) (ec48127_5092_1_1021 B K H a g)

omit g in
theorem ec48127_5092_1_1023 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_5092_1_112 (ec48127_5092_1_458 B K H a) ec48127_5092_1_284) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec48127_5092_1_112 (ec48127_5092_1_458 B K H a) ec48127_5092_1_284) (ec48127_5092_1_649 B K H a) (ec48127_5092_1_175 K) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec48127_5092_1_66 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec48127_5092_1_458 B K H a) (ec48127_5092_1_540 B K H a) ec48127_5092_1_284 ec48127_5092_1_284 (@Finset.sum_le_sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) Real Real.instAddCommMonoid Real.instPreorder (ec48127_5092_1_328 B K H a) (ec48127_5092_1_417 B K H a) (ec48127_5092_1_240 B K H a) ec48127_5092_1_66 fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (x : @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))) (ec48127_5092_1_240 B K H a) i) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len_le' B K H a g i) (@le_rfl.{0} Real Real.instPreorder ec48127_5092_1_284)) (ec48127_5092_1_1022 B K H a g)

omit g in
theorem ec48127_5092_1_1025 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_5092_1_709 B K H a) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec48127_5092_1_709 B K H a) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_680 B K H a) (ec48127_5092_1_175 K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec48127_5092_1_709 B K H a) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_680 B K H a) (ec48127_5092_1_175 K))) (@congrFun'.{1, 1} Real Prop (@LE.le.{0} Real Real.instLE (ec48127_5092_1_709 B K H a)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_680 B K H a)) (@congrArg.{1, 1} Real (Real → Prop) (ec48127_5092_1_709 B K H a) (ec48127_5092_1_680 B K H a) (@LE.le.{0} Real Real.instLE) (@congrFun'.{1, 1} Real Real (ec48127_5092_1_665 B K H a) (ec48127_5092_1_648 B K H a) (@congrArg.{1, 1} Real (Real → Real) (ec48127_5092_1_591 B K H a) (ec48127_5092_1_541 B K H a) ec48127_5092_1_364 (@Finset.sum_congr.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) Real (ec48127_5092_1_240 B K H a) (ec48127_5092_1_240 B K H a) ec48127_5092_1_107 (ec48127_5092_1_443 B K H a) (ec48127_5092_1_389 B K H a) (@Eq.refl.{1} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (ec48127_5092_1_240 B K H a)) fun (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (a_1 : @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@SetLike.instMembership.{0, 0} (Finset.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (@Finset.instSetLike.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a))) (ec48127_5092_1_240 B K H a) x) ↦ @congrArg.{1, 1} Nat Real (@Fintype.card.{0} (Fin (ec48127_5092_1_1024 B K H a x)) (Fin.fintype (ec48127_5092_1_1024 B K H a x))) (ec48127_5092_1_1024 B K H a x) ec48127_5092_1_222 (Fintype.card_fin (ec48127_5092_1_1024 B K H a x)))) ec48127_5092_1_284)) (ec48127_5092_1_175 K))) (ec48127_5092_1_1023 B K H a g)

omit g in
theorem ec48127_5092_1_1026 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_5092_1_688 B K H a) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec48127_5092_1_688 B K H a) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_709 B K H a) (ec48127_5092_1_175 K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec48127_5092_1_688 B K H a) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_709 B K H a) (ec48127_5092_1_175 K))) (@ec48127_5092_1_15 (ec48127_5092_1_222 (ec48127_5092_1_505 B K H a)) (ec48127_5092_1_591 B K H a) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec48127_5092_1_364 _a ec48127_5092_1_284) (ec48127_5092_1_175 K)) (@Nat.cast_sum.{0, 0} Real (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ec48127_5092_1_52 (ec48127_5092_1_240 B K H a) (ec48127_5092_1_381 B K H a)))) (ec48127_5092_1_1025 B K H a g)

omit g in
theorem ec48127_5092_1_1027 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_555 B K H a)) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_555 B K H a)) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_688 B K H a) (ec48127_5092_1_175 K)) ((by (try delta Real.instNatCast); exact (@ec48127_5092_1_15 (ec48127_5092_1_167 (ec48127_5092_1_555 B K H a)) (ec48127_5092_1_688 B K H a) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec48127_5092_1_175 K)) (@Nat.cast_add_one.{0} Real ec48127_5092_1_71 (ec48127_5092_1_505 B K H a))))) (ec48127_5092_1_1026 B K H a g)

omit g in
theorem ec48127_5092_1_1028 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_653 B K H a)) (ec48127_5092_1_175 K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_653 B K H a)) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_555 B K H a)) (ec48127_5092_1_175 K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_653 B K H a)) (ec48127_5092_1_175 K)) (@LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_555 B K H a)) (ec48127_5092_1_175 K))) (@ec48127_5092_1_21 (ec48127_5092_1_578 B K H a) (ec48127_5092_1_505 B K H a) (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_123 _a ec48127_5092_1_78)) (ec48127_5092_1_175 K)) (@Fintype.card_sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i)) (ec48127_5092_1_49 B K H a) (ec48127_5092_1_287 B K H a)))) (ec48127_5092_1_1027 B K H a g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma card_axis : Fintype.card a.Axis ≤ exp^[2] K := by
  exact (@Eq.mpr (@LE.le Real Real.instLE (ec48127_5092_1_23 (@Fintype.card (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec48127_5092_1_575 B K H a))) (ec48127_5092_1_175 K)) (@LE.le Real Real.instLE (ec48127_5092_1_23 (ec48127_5092_1_653 B K H a)) (ec48127_5092_1_175 K)) ((by (try delta OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis); exact (@ec48127_5092_1_21 (@Fintype.card (Option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i))) (ec48127_5092_1_575 B K H a)) (ec48127_5092_1_653 B K H a) (fun (_a : Nat) ↦ @LE.le Real Real.instLE (ec48127_5092_1_23 _a) (ec48127_5092_1_175 K)) (@Fintype.card_option (@Sigma (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_5092_1_75 B K H a i)) (ec48127_5092_1_469 B K H a))))) (ec48127_5092_1_1028 B K H a g))

/-! ## Target -/

/-! ## Lift -/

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

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73929_3569_1_2

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_30 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec73929_3569_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec73929_3569_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec73929_3569_1_1

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49360) ec73929_3569_1_4

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_36 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (B : Real) ↦ ec73929_3569_1_0 B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1657 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_4222_1_672 ec27162_4222_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_590 ec27162_4222_1_817) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1434 A D κ H c S ec27162_4222_1_193 ec27162_4222_1_672 ec27162_4222_1_590 ec27162_4222_1_817 (ec27162_4222_1_1428 A D κ H c S ec27162_4222_1_102 ec27162_4222_1_563 (nat_lit 10000000000) (ec27162_4222_1_1424 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294901762865477119900)) (ec27162_4222_1_1611 A D κ H c S))) (ec27162_4222_1_1418 A D κ H c S ec27162_4222_1_456 ec27162_4222_1_672 (ec27162_4222_1_1352 A D κ H c S) (ec27162_4222_1_1555 A D κ H c S))

omit g in
theorem ec27162_4222_1_1660 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_590 ec27162_4222_1_817) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1657 A D κ H c S ec27162_4222_1_1052

omit g in
theorem ec27162_4222_1_1675 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 107372543974)) ec27162_4222_1_1054) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1054 Bool.false (nat_lit 107372543974) (ec27162_4222_1_1660 A D κ H c S)

omit g in
theorem ec27162_4222_1_1747 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_505 ec27162_4222_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_606 ec27162_4222_1_584) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1429 A D κ H c S ec27162_4222_1_505 ec27162_4222_1_166 ec27162_4222_1_606 ec27162_4222_1_584 (ec27162_4222_1_1428 A D κ H c S ec27162_4222_1_475 ec27162_4222_1_589 (nat_lit 100) (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_51 ec27162_4222_1_475 ec27162_4222_1_307 (ec27162_4222_1_1608 A D κ H c S))) (ec27162_4222_1_1448 A D κ H c S (nat_lit 70) (ec27162_4222_1_1618 A D κ H c S))

omit g in
theorem ec27162_4222_1_1748 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_606 ec27162_4222_1_584) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1747 A D κ H c S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_4222_1_1759 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec27162_4222_1_959) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_959 Bool.true (nat_lit 2147483647) (ec27162_4222_1_1748 A D κ H c S)

omit g in
theorem ec27162_4222_1_1803 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_1341 A D κ H c S) ec27162_4222_1_1177 → @Eq.{1} Real (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1341 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_950 ec27162_4222_1_1177) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1540 A D κ H c B S (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1341 A D κ H c S) ec27162_4222_1_950 ec27162_4222_1_1177 (ec27162_4222_1_1766 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1829 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_170 ec27162_4222_1_728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_930 ec27162_4222_1_728) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1539 A D κ H c B S (ec27162_4222_1_11 A) ec27162_4222_1_170 ec27162_4222_1_930 ec27162_4222_1_728 (ec27162_4222_1_1800 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1834 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1104 ec27162_4222_1_1068) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1104 ec27162_4222_1_1068 Bool.false Bool.false (ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1095 Bool.false (nat_lit 107374182374) (ec27162_4222_1_1432 A D κ H c S A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_669 ec27162_4222_1_831 (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_245 A (ec27162_4222_1_1193 A D κ H c S) (ec27162_4222_1_1598 A D κ H c S)) (ec27162_4222_1_1561 A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A))) (ec27162_4222_1_1675 A D κ H c S)

omit g in
theorem ec27162_4222_1_1874 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_630 ec27162_4222_1_982) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_630 ec27162_4222_1_982 Bool.true Bool.true (ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_581 Bool.true (nat_lit 1073725436163676093414) (ec27162_4222_1_1429 A D κ H c S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1425 A D κ H c S)) (ec27162_4222_1_1618 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27162_4222_1_1759 A D κ H c S)

omit g in
theorem ec27162_4222_1_1917 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_443 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_123) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_123 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_828 B) (ec27162_4222_1_1907 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1934 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) ec27162_4222_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_82) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_82 ec27162_4222_1_475 (ec27162_4222_1_448 B) (ec27162_4222_1_1915 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1937 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1073 ec27162_4222_1_1268) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1681 A D κ H c S (ec27162_4222_1_1834 A D κ H c S)

omit g in
theorem ec27162_4222_1_1938 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_947 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S)) (Nat.add ec27162_4222_1_785 ec27162_4222_1_947) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1539 A D κ H c B S (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_785 ec27162_4222_1_947 (ec27162_4222_1_1917 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1941 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_30 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_664 ec27162_4222_1_46) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_46 (ec27162_4222_1_30 B) ec27162_4222_1_311 (ec27162_4222_1_1933 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1942 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) (ec27162_4222_1_30 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 ec27162_4222_1_46) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_46 (ec27162_4222_1_30 B) ec27162_4222_1_311 (ec27162_4222_1_1933 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1948 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec27162_4222_1_475) (Nat.mul (nat_lit 3) ec27162_4222_1_757) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1545 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_757 (nat_lit 3) (ec27162_4222_1_1934 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1949 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31691265003861060642072639897600) ec27162_4222_1_664 (ec27162_4222_1_1532 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_664 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1534 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31691265003861060642072639897600)) (ec27162_4222_1_1943 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1952 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1097 ec27162_4222_1_1131) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1097 ec27162_4222_1_1131 Bool.false Bool.true (ec27162_4222_1_1436 A D κ H c S ec27162_4222_1_1085 Bool.false (nat_lit 107372543974) (ec27162_4222_1_1432 A D κ H c S ec27162_4222_1_672 A ec27162_4222_1_807 ec27162_4222_1_668 (ec27162_4222_1_1424 A D κ H c S ec27162_4222_1_456 ec27162_4222_1_672 (ec27162_4222_1_1352 A D κ H c S) (ec27162_4222_1_1555 A D κ H c S)) (ec27162_4222_1_1599 A D κ H c S) (ec27162_4222_1_216 A D κ H c B K g))) (ec27162_4222_1_1874 A D κ H c S)

omit g in
theorem ec27162_4222_1_1953 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (ec27162_4222_1_1213 A D κ H c S) ec27162_4222_1_1187 → @LE.le.{0} Real Real.instLE (ec27162_4222_1_30 B) (ec27162_4222_1_1213 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_727 ec27162_4222_1_1187) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1543 A D κ H c B S (ec27162_4222_1_30 B) (ec27162_4222_1_1213 A D κ H c S) ec27162_4222_1_727 ec27162_4222_1_1187 (ec27162_4222_1_1941 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1962 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1292 ec27162_4222_1_1345) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1292 ec27162_4222_1_1345 Bool.true Bool.false (ec27162_4222_1_1952 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1968 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_4222_1_102) (Nat.mul (nat_lit 1048576) ec27162_4222_1_684) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1547 A D κ H c B S (nat_lit 1048576) (ec27162_4222_1_1949 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1991 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_510) (Nat.add ec27162_4222_1_1011 ec27162_4222_1_791) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1539 A D κ H c B S (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_510 ec27162_4222_1_1011 ec27162_4222_1_791 (ec27162_4222_1_1534 A D κ H c B S ec27162_4222_1_646 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_1528 A D κ H c B S) (ec27162_4222_1_1533 A D κ H c B S)) (ec27162_4222_1_1948 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2022 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_170) (Nat.add ec27162_4222_1_1004 ec27162_4222_1_728) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1539 A D κ H c B S (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_170 ec27162_4222_1_1004 ec27162_4222_1_728 (ec27162_4222_1_1613 A D κ H c B S) (ec27162_4222_1_1968 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2038 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S)) (Nat.add ec27162_4222_1_785 ec27162_4222_1_947) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1938 A D κ H c B S (ec27162_4222_1_1764 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2058 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1136 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_170) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1016 ec27162_4222_1_1158) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1542 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1136 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_170) ec27162_4222_1_1016 ec27162_4222_1_1158 (ec27162_4222_1_1544 A D κ H c B S (ec27162_4222_1_1136 A D κ H c S) ec27162_4222_1_1009 (nat_lit 65536) (ec27162_4222_1_1536 A D κ H c B S ec27162_4222_1_646 (ec27162_4222_1_1136 A D κ H c S) (ec27162_4222_1_1528 A D κ H c B S) (ec27162_4222_1_1533 A D κ H c B S))) (ec27162_4222_1_2022 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2059 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1016 ec27162_4222_1_1158) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2058 A D κ H c B S ((ec27162_4222_1_1138 A D κ H c S).2.1 (ec27162_4222_1_1462 A D κ H c S))

omit g in
theorem ec27162_4222_1_2065 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 6553599)) ec27162_4222_1_1290) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1290 Bool.true (nat_lit 6553599) (ec27162_4222_1_2059 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2066 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_111 A) (ec27162_4222_1_30 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_906 ec27162_4222_1_712) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1854 A D κ H c B S (ec27162_4222_1_1942 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2067 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_906 ec27162_4222_1_712) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_2066 A D κ H c B S (ec27162_4222_1_469 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_2074 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1535 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_11 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_930 ec27162_4222_1_728) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1829 A D κ H c B S (ec27162_4222_1_1968 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2076 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 429496729599)) ec27162_4222_1_1125) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1125 Bool.false (nat_lit 429496729599) (ec27162_4222_1_2067 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2081 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1341 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_950 ec27162_4222_1_1177) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1803 A D κ H c B S (ec27162_4222_1_2008 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2082 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_950 ec27162_4222_1_1177) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2081 A D κ H c B S (ec27162_4222_1_1336 A D κ H c S)

omit g in
theorem ec27162_4222_1_2086 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1281) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1281 Bool.false (nat_lit 1638399) (ec27162_4222_1_2082 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2090 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1311 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1282 ec27162_4222_1_1311) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1282 ec27162_4222_1_1311 Bool.false Bool.false (ec27162_4222_1_2086 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2094 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1362 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1140 ec27162_4222_1_1362) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1140 ec27162_4222_1_1362 Bool.true Bool.true (ec27162_4222_1_2093 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2095 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1292 ec27162_4222_1_1345) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1962 A D κ H c B K S g (ec27162_4222_1_1937 A D κ H c S)

omit g in
theorem ec27162_4222_1_2098 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) ec27162_4222_1_1498 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1425 A D κ H c S) (Nat.add ec27162_4222_1_1446 ec27162_4222_1_1498) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1435 A D κ H c S ec27162_4222_1_1446 ec27162_4222_1_1498 Bool.true Bool.true (ec27162_4222_1_2095 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2106 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1361 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_886 ec27162_4222_1_1146) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1869 A D κ H c B S (ec27162_4222_1_2038 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2107 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_886 ec27162_4222_1_1146) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2106 A D κ H c B S (ec27162_4222_1_1354 A D κ H c S)

omit g in
theorem ec27162_4222_1_2110 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_141 A) (ec27162_4222_1_335 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_976 ec27162_4222_1_1128) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1781 A D κ H c B S (ec27162_4222_1_2074 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2111 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_976 ec27162_4222_1_1128) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2110 A D κ H c B S (ec27162_4222_1_391 A)

omit g in
theorem ec27162_4222_1_2113 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_30 B) (ec27162_4222_1_1213 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_727 ec27162_4222_1_1187) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1953 A D κ H c B S (ec27162_4222_1_1991 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2117 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1252) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1252 Bool.false (nat_lit 1638399) (ec27162_4222_1_2107 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2118 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_1261) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1541 A D κ H c B S ec27162_4222_1_1261 Bool.true (nat_lit 24) (ec27162_4222_1_2111 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2122 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1258 ec27162_4222_1_1192) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1258 ec27162_4222_1_1192 Bool.false Bool.false (ec27162_4222_1_2117 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2123 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1291 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1265 ec27162_4222_1_1291) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1265 ec27162_4222_1_1291 Bool.true Bool.true (ec27162_4222_1_2118 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2126 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1235 ec27162_4222_1_1133) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1852 A D κ H c B S (ec27162_4222_1_2076 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2149 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1282 ec27162_4222_1_1311) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2090 A D κ H c B S (ec27162_4222_1_1973 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2150 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1412 ec27162_4222_1_1338) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1412 ec27162_4222_1_1338 Bool.false Bool.false (ec27162_4222_1_2149 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2159 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1258 ec27162_4222_1_1192) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2122 A D κ H c B S (ec27162_4222_1_2018 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2166 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1265 ec27162_4222_1_1291) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2123 A D κ H c B S (ec27162_4222_1_2065 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2167 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1407 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1403 ec27162_4222_1_1407) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1403 ec27162_4222_1_1407 Bool.true Bool.true (ec27162_4222_1_2166 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2172 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1412 ec27162_4222_1_1338) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_2150 A D κ H c B S (ec27162_4222_1_2126 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2174 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) ec27162_4222_1_1492 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1535 A D κ H c B S) (Nat.add ec27162_4222_1_1468 ec27162_4222_1_1492) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1546 A D κ H c B S ec27162_4222_1_1468 ec27162_4222_1_1492 Bool.false Bool.true (ec27162_4222_1_2172 A D κ H c B K S g)

end Setup

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_7006_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1102916) ec27162_7006_1_198

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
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

@[reducible] noncomputable def ec74239_1292_1_109 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec74239_1292_1_97

@[reducible] noncomputable def ec74239_1292_1_154 :
    Nat :=
  Nat.add ec74239_1292_1_124 ec74239_1292_1_109

@[reducible] noncomputable def ec74239_1292_1_160 :
    Nat :=
  Nat.add ec74239_1292_1_110 ec74239_1292_1_131

@[reducible] noncomputable def ec74239_1292_1_161 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 536870876)) ec74239_1292_1_160

@[reducible] noncomputable def ec74239_1292_1_164 :
    Nat :=
  Nat.add ec74239_1292_1_129 ec74239_1292_1_127

@[reducible] noncomputable def ec74239_1292_1_166 :
    Nat :=
  ec74239_1292_1_7 ec74239_1292_1_164

@[reducible] noncomputable def ec74239_1292_1_195 :
    Nat :=
  Nat.add ec74239_1292_1_168 ec74239_1292_1_126

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


