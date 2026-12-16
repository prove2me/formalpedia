-- Prove2me | Definitions.hex_9d.hex_b4.Def_OAIQ844VE276
-- name    : OAIQ844VE276
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:49:15.713484+00:00
-- url     : https://prove2.me/theorems/9db4bf8c-5452-55a1-a4ce-4117f799562e
-- title:
--   Definitions bundle OAIQ844VE276 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 154 declarations of OpenAI's Lean: 133 definitions and 21 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_110`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_70`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_71`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_75`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_76`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_81`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_83`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_84`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_99`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_10`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1164`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_120`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1231`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1234`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1236`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1245`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1307`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1311`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1344`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1350` and 93 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE262`, `OAIQ844VE263`, `OAIQ844VE264` and `OAIQ844VE266` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE290`, `OAIQ844VE291`, `OAIQ844VE292` and `OAIQ844VE295`.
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
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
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
import Mathlib.RingTheory.Congruence.Defs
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
import Definitions.hex_db.hex_9d.Def_OAIQ844VE262
import Definitions.hex_a0.hex_b5.Def_OAIQ844VE263
import Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
import Definitions.hex_3f.hex_b4.Def_OAIQ844VE266

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec70422_1646_1_1716 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_491 ec70422_1646_1_628) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1562 n K I ec_h0 (ec70422_1646_1_1682 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1717 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 104857574)) ec70422_1646_1_865) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1197 n K I ec_h0 ec70422_1646_1_865 Bool.true (nat_lit 104857574) (ec70422_1646_1_1716 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1721 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) ec70422_1646_1_924 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_873 ec70422_1646_1_924) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1200 n K I ec_h0 ec70422_1646_1_873 ec70422_1646_1_924 Bool.true Bool.false (ec70422_1646_1_1717 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1724 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 65535)) ec70422_1646_1_863) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1224 n K I ec_h0 ec70422_1646_1_863 Bool.true (nat_lit 65535) (ec70422_1646_1_1723 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1725 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) ec70422_1646_1_894 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1216 n K I ec_h0) (Nat.add ec70422_1646_1_874 ec70422_1646_1_894) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1220 n K I ec_h0 ec70422_1646_1_874 ec70422_1646_1_894 Bool.true Bool.true (ec70422_1646_1_1724 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1727 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_503 ec70422_1646_1_686) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1641 n K I ec_h0 (ec70422_1646_1_1682 n hn)

omit [Fintype I] in
theorem ec70422_1646_1_1728 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.mul (Nat.succ (nat_lit 49)) ec70422_1646_1_884) Bool.true :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1272 n K I ec_h0 ec70422_1646_1_884 Bool.true (nat_lit 49) (ec70422_1646_1_1727 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1729 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_948 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_901 ec70422_1646_1_948) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_901 ec70422_1646_1_948 Bool.true Bool.false (ec70422_1646_1_1728 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1741 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1190 n K I ec_h0) (Nat.add ec70422_1646_1_873 ec70422_1646_1_924) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) ↦ ec70422_1646_1_1721 n K I ec_h0 hn (ec70422_1646_1_1581 n K I ec_h0 hn hi)

omit [Fintype I] in
theorem ec70422_1646_1_1743 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_901 ec70422_1646_1_948) (Bool.or Bool.true Bool.false) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1729 n K I ec_h0 hn (ec70422_1646_1_1583 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1744 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) ec70422_1646_1_1148 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70422_1646_1_1261 n K I ec_h0) (Nat.add ec70422_1646_1_1085 ec70422_1646_1_1148) (Bool.or Bool.true Bool.true) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ ec70422_1646_1_1275 n K I ec_h0 ec70422_1646_1_1085 ec70422_1646_1_1148 Bool.true Bool.true (ec70422_1646_1_1743 n K I ec_h0 hn)

omit [Fintype I] in
theorem ec70422_1646_1_1770 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) → False :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n))) ↦ ec70422_1646_1_1285 n (ec70422_1646_1_1694 n (ec70422_1646_1_1387 n (ec70422_1646_1_1330 n (ec70422_1646_1_1339 n hn (ec70422_1646_1_1152 n (ec70422_1646_1_1348 n (ec70422_1646_1_1292 n hn (ec70422_1646_1_1615 n K (ec70422_1646_1_1756 n K (ec70422_1646_1_1753 n K hK (ec70422_1646_1_1766 n K ec70422_1646_1_1141 ec70422_1646_1_1089 Bool.false Bool.true (ec70422_1646_1_1766 n K ec70422_1646_1_1074 ec70422_1646_1_978 Bool.false Bool.false (ec70422_1646_1_1765 n K ec70422_1646_1_1071 Bool.false (nat_lit 2097151) (ec70422_1646_1_1611 n K ((ec70422_1646_1_1764 n K).2.2.2.2.1 (ec70422_1646_1_1769 n K h)))) (ec70422_1646_1_1765 n K ec70422_1646_1_969 Bool.false (nat_lit 2097151) (ec70422_1646_1_1536 n K (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec70422_1646_1_496 n) (ec70422_1646_1_348 n) (ec70422_1646_1_7 n hn) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1646_1_496 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_496 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1646_1_1767 n K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_496 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_334 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_1767 n K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1646_1_1764 n K).1 (ec70422_1646_1_363 K (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_47 K) (ec70422_1646_1_334 K) (ec70422_1646_1_45 K (ec70422_1646_1_637 n K hK)) (ec70422_1646_1_839 K)))) (ec70422_1646_1_1769 n K h))))))) (ec70422_1646_1_1766 n K ec70422_1646_1_953 ec70422_1646_1_904 Bool.true Bool.true (ec70422_1646_1_1765 n K ec70422_1646_1_944 Bool.true (nat_lit 2097151) (ec70422_1646_1_1596 n K (ec70422_1646_1_556 n (ec70422_1646_1_1767 n K) (ec70422_1646_1_1768 n K h) (ec70422_1646_1_1295 n hn)))) (ec70422_1646_1_1732 n K hn))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1646_1_1771 :
    ∀ (n K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → @LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n) :=
  fun (n K : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (ec70422_1646_1_1770 n K hn hK)

omit [Fintype I] in
theorem ec70422_1646_1_1772 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → @LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89 → And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ @And.intro (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) (ec70422_1646_1_1771 n K hn hK)

omit [Fintype I] in
theorem ec70422_1646_1_1818 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → @LT.lt.{0} Real Real.instLT (ec70422_1646_1_1778 I ec_h0) (ec70422_1646_1_666 n I ec_h0) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ ec70422_1646_1_1793 n I ec_h0 (ec70422_1646_1_1778 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_1778 I ec_h0)) (ec70422_1646_1_685 n I ec_h0) (ec70422_1646_1_501 I ec_h0) (ec70422_1646_1_91 (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_1775 I ec_h0) (ec70422_1646_1_1793 n I ec_h0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_1788 n I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1646_1_1794 n K I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_1788 n I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_334 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_1794 n K I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1646_1_1802 n K I ec_h0).1 (ec70422_1646_1_363 K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70422_1646_1_334 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70422_1646_1_334 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70422_1646_1_1794 n K I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec70422_1646_1_851 n K I ec_h0).1 (ec70422_1646_1_1780 n I ec_h0)) (ec70422_1646_1_1813 n K I ec_h0 h))))) (ec70422_1646_1_1813 n K I ec_h0 h)))) (ec70422_1646_1_1655 n K I ec_h0 (ec70422_1646_1_1749 n K I ec_h0 (ec70422_1646_1_1707 n K I ec_h0 hK (ec70422_1646_1_1807 n K I ec_h0 ec70422_1646_1_1105 ec70422_1646_1_1075 Bool.true Bool.true (ec70422_1646_1_1807 n K I ec_h0 ec70422_1646_1_881 ec70422_1646_1_1041 Bool.true Bool.false (ec70422_1646_1_1798 n K I ec_h0 ec70422_1646_1_877 Bool.true (nat_lit 104857599) (ec70422_1646_1_1506 n K I ec_h0 (ec70422_1646_1_1814 n K I ec_h0 h))) (ec70422_1646_1_1798 n K I ec_h0 ec70422_1646_1_1040 Bool.false (nat_lit 104857599) (ec70422_1646_1_1544 n K I ec_h0 (ec70422_1646_1_1815 n K I ec_h0 h)))) (ec70422_1646_1_1741 n K I ec_h0 hn hi))))))

omit [Fintype I] in
theorem ec70422_1646_1_1819 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) → False :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) ↦ ec70422_1646_1_1285 n (ec70422_1646_1_1694 n (ec70422_1646_1_1387 n (ec70422_1646_1_1330 n (ec70422_1646_1_1339 n hn (ec70422_1646_1_1152 n (ec70422_1646_1_1348 n (ec70422_1646_1_1292 n hn (ec70422_1646_1_1532 n K I ec_h0 (ec70422_1646_1_1758 n K I ec_h0 (ec70422_1646_1_1797 n K I ec_h0 ec70422_1646_1_1143 ec70422_1646_1_1183 Bool.true Bool.true (ec70422_1646_1_1602 n K I ec_h0 (ec70422_1646_1_1657 n K I ec_h0 hK (ec70422_1646_1_1805 n K I ec_h0 ec70422_1646_1_916 Bool.true (nat_lit 99) (ec70422_1646_1_1569 n K I ec_h0 (ec70422_1646_1_1814 n K I ec_h0 h))))) (ec70422_1646_1_1744 n K I ec_h0 hn (ec70422_1646_1_1797 n K I ec_h0 ec70422_1646_1_1070 ec70422_1646_1_1032 Bool.false Bool.true (ec70422_1646_1_1805 n K I ec_h0 ec70422_1646_1_1061 Bool.false (nat_lit 99) (ec70422_1646_1_1539 n K I ec_h0 ((ec70422_1646_1_1774 n K).2.2.2.2.2.2.2.2.2.2.1 ((ec70422_1646_1_1774 n K).1 (ec70422_1646_1_1817 n K I ec_h0 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516700921888) ec70422_1646_1_446 (ec70422_1646_1_1212 n K I ec_h0) (Nat.add ec70422_1646_1_1186 ec70422_1646_1_1280) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_552 n) (nat_lit 0) (ec70422_1646_1_448 ec70422_1646_1_311) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1646_1_1216 n K I ec_h0)) (ec70422_1646_1_1215 n K I ec_h0 ec70422_1646_1_311 (ec70422_1646_1_552 n) (ec70422_1646_1_1065 n K I ec_h0) (ec70422_1646_1_1328 n K I ec_h0)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec70422_1646_1_1751 n K I ec_h0 (ec70422_1646_1_1806 n K I ec_h0 ec70422_1646_1_1130 ec70422_1646_1_1180 Bool.true Bool.true (ec70422_1646_1_1486 n K I ec_h0 (ec70422_1646_1_1610 n K I ec_h0 hK (ec70422_1646_1_1795 n K I ec_h0 ec70422_1646_1_889 Bool.true (nat_lit 65535) (ec70422_1646_1_1510 n K I ec_h0 (ec70422_1646_1_1814 n K I ec_h0 h))))) (ec70422_1646_1_1806 n K I ec_h0 ec70422_1646_1_1147 ec70422_1646_1_1068 Bool.true Bool.true (ec70422_1646_1_1806 n K I ec_h0 ec70422_1646_1_1053 ec70422_1646_1_1037 Bool.false Bool.true (ec70422_1646_1_1795 n K I ec_h0 ec70422_1646_1_1048 Bool.false (nat_lit 65535) (ec70422_1646_1_1448 n K I ec_h0 (ec70422_1646_1_1815 n K I ec_h0 h))) (ec70422_1646_1_1679 n K I ec_h0)) (ec70422_1646_1_1725 n K I ec_h0 hn (ec70422_1646_1_1537 n K I ec_h0 (ec70422_1646_1_1818 n K I ec_h0 hn hi hK h))))))))))) (ec70422_1646_1_1805 n K I ec_h0 ec70422_1646_1_1024 Bool.true (nat_lit 99) (ec70422_1646_1_1703 n K I ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec70422_1646_1_1811 n K I ec_h0) (ec70422_1646_1_1773 n K) (ec70422_1646_1_1816 n K I ec_h0 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec70422_1646_1_123 (ec70422_1646_1_1072 n K I ec_h0) (Nat.add ec70422_1646_1_451 ec70422_1646_1_395) (ec70422_1646_1_1811 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70422_1646_1_1773 n K)) (ec70422_1646_1_146 (nat_lit 1)) (Nat.mul (nat_lit 2) ec70422_1646_1_276) (ec70422_1646_1_1808 n K I ec_h0 (nat_lit 1) (ec70422_1646_1_1811 n K I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70422_1646_1_1801 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70422_1646_1_1810 n K I ec_h0) (ec70422_1646_1_1773 n K) ec70422_1646_1_276 (nat_lit 2) (ec70422_1646_1_1809 n K I ec_h0 ec70422_1646_1_55 (ec70422_1646_1_1773 n K) (ec70422_1646_1_1800 n K I ec_h0) (ec70422_1646_1_1796 n K I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1810 n K I ec_h0) ec70422_1646_1_451 ec70422_1646_1_395 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1810 n K I ec_h0) ec70422_1646_1_420 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1810 n K I ec_h0) (ec70422_1646_1_1779 n K) (ec70422_1646_1_1773 n K) ec70422_1646_1_230 ec70422_1646_1_298 (ec70422_1646_1_1809 n K I ec_h0 ec70422_1646_1_35 (ec70422_1646_1_1779 n K) (ec70422_1646_1_1804 n K I ec_h0) (ec70422_1646_1_1803 n K I ec_h0)) (ec70422_1646_1_1808 n K I ec_h0 ec70422_1646_1_55 (ec70422_1646_1_1773 n K) (ec70422_1646_1_1800 n K I ec_h0) (ec70422_1646_1_1796 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70422_1646_1_47 K) (ec70422_1646_1_496 n) (ec70422_1646_1_552 n) (ec70422_1646_1_1779 n K) (ec70422_1646_1_1773 n K) (ec70422_1646_1_1777 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70422_1646_1_1773 n K)) (ec70422_1646_1_411 n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1810 n K I ec_h0) (ec70422_1646_1_1811 n K I ec_h0) (ec70422_1646_1_1776 n K) ec70422_1646_1_167 ec70422_1646_1_290 (ec70422_1646_1_1809 n K I ec_h0 (nat_lit 1) (ec70422_1646_1_1811 n K I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec70422_1646_1_1801 n K I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70422_1646_1_1810 n K I ec_h0) (ec70422_1646_1_1779 n K) ec70422_1646_1_214 (nat_lit 2) (ec70422_1646_1_1808 n K I ec_h0 ec70422_1646_1_35 (ec70422_1646_1_1779 n K) (ec70422_1646_1_1804 n K I ec_h0) (ec70422_1646_1_1803 n K I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec70422_1646_1_47 K) (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_520 n) (ec70422_1646_1_1811 n K I ec_h0) (ec70422_1646_1_1776 n K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70422_1646_1_244 K (ec70422_1646_1_1788 n I ec_h0)) (ec70422_1646_1_1811 n K I ec_h0) (ec70422_1646_1_1799 n K I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70422_1646_1_47 K) (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_339 K) (ec70422_1646_1_1790 n I ec_h0) (ec70422_1646_1_1799 n K I ec_h0) (ec70422_1646_1_69 K) (ec70422_1646_1_1789 n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_339 K) ec70422_1646_1_89 (ec70422_1646_1_339 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec70422_1646_1_339 K)))) (ec70422_1646_1_677 n I ec_h0 (ec70422_1646_1_47 K) (ec70422_1646_1_1790 n I ec_h0) (ec70422_1646_1_339 K) (ec70422_1646_1_1799 n K I ec_h0) (ec70422_1646_1_1789 n I ec_h0) (ec70422_1646_1_69 K) (ec70422_1646_1_729 n I ec_h0 (ec70422_1646_1_339 K) (ec70422_1646_1_339 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70422_1646_1_339 K))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec70422_1646_1_47 K) (nat_lit 2) (ec70422_1646_1_496 n) (ec70422_1646_1_1779 n K) (ec70422_1646_1_1777 n K)) (ec70422_1646_1_1817 n K I ec_h0 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec70422_1646_1_117 (ec70422_1646_1_965 n I ec_h0) (Nat.add ec70422_1646_1_596 ec70422_1646_1_404) (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_520 n) ec70422_1646_1_171 (Nat.mul (nat_lit 2) ec70422_1646_1_299) (ec70422_1646_1_1792 n I ec_h0) (ec70422_1646_1_1791 n I ec_h0 (ec70422_1646_1_496 n) ec70422_1646_1_299 (nat_lit 2) (ec70422_1646_1_1784 n I ec_h0 ec70422_1646_1_52 (ec70422_1646_1_496 n) (ec70422_1646_1_1782 n I ec_h0) (ec70422_1646_1_1787 n I ec_h0))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_1781 n I ec_h0) ec70422_1646_1_596 ec70422_1646_1_404 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70422_1646_1_1781 n I ec_h0) ec70422_1646_1_533 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_1646_1_1781 n I ec_h0) (ec70422_1646_1_1788 n I ec_h0) (ec70422_1646_1_607 n I ec_h0) ec70422_1646_1_178 ec70422_1646_1_421 (ec70422_1646_1_1784 n I ec_h0 (nat_lit 1) (ec70422_1646_1_1788 n I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec70422_1646_1_1207 n I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70422_1646_1_1781 n I ec_h0) (ec70422_1646_1_496 n) (ec70422_1646_1_1775 I ec_h0) ec70422_1646_1_289 ec70422_1646_1_238 (ec70422_1646_1_1783 n I ec_h0 ec70422_1646_1_52 (ec70422_1646_1_496 n) (ec70422_1646_1_1782 n I ec_h0) (ec70422_1646_1_1787 n I ec_h0)) (ec70422_1646_1_1783 n I ec_h0 ec70422_1646_1_13 (ec70422_1646_1_1775 I ec_h0) (ec70422_1646_1_1786 n I ec_h0) (ec70422_1646_1_1785 n I ec_h0))) (ec70422_1646_1_603 n I ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_1781 n I ec_h0) (ec70422_1646_1_1778 I ec_h0) (ec70422_1646_1_1788 n I ec_h0) ec70422_1646_1_265 ec70422_1646_1_171 (ec70422_1646_1_1791 n I ec_h0 (ec70422_1646_1_1775 I ec_h0) ec70422_1646_1_224 (nat_lit 2) (ec70422_1646_1_1784 n I ec_h0 ec70422_1646_1_13 (ec70422_1646_1_1775 I ec_h0) (ec70422_1646_1_1786 n I ec_h0) (ec70422_1646_1_1785 n I ec_h0))) (ec70422_1646_1_1792 n I ec_h0) (ec70422_1646_1_1818 n K I ec_h0 hn hi hK h))))))))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec70422_1646_1_1820 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → @LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89 :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) (ec70422_1646_1_1819 n K I ec_h0 hn hi hK)

omit [Fintype I] in
theorem ec70422_1646_1_1821 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1772 n K I ec_h0 hn hK (ec70422_1646_1_1820 n K I ec_h0 hn hi hK)

omit [Fintype I] in
theorem ec70422_1646_1_1822 :
    ∀ (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K → And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n)) (And (@LE.le.{0} Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le.{0} Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (hi : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (hK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) K) ↦ ec70422_1646_1_1763 n K I ec_h0 hn hK (ec70422_1646_1_1821 n K I ec_h0 hn hi hK)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma margins (hn : 10 ≤ n) (hi : Fintype.card I ≤ n) (hK : exp (n ^ 64) ≤ K) :
    let ε := 1 / K
    let d := ((generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊ : ℕ) : ℝ)
    0 < ε ∧ ε ≤ 1 / n ^ 6 ∧ d * ε ≤ 1 / n ^ 6 ∧ (d + Fintype.card I) * ε ≤ 1 := by
  exact (by rename_i ec_h0; exact (@And.intro (@LT.lt Real Real.instLT ec70422_1646_1_84 (ec70422_1646_1_324 K)) (And (@LE.le Real Real.instLE (ec70422_1646_1_324 K) (ec70422_1646_1_502 n)) (And (@LE.le Real Real.instLE (ec70422_1646_1_763 n K) (ec70422_1646_1_502 n)) (@LE.le Real Real.instLE (ec70422_1646_1_854 n K I ec_h0) ec70422_1646_1_89))) (@Classical.byContradiction (@LT.lt Real Real.instLT ec70422_1646_1_84 (ec70422_1646_1_324 K)) fun (h : Not (@LT.lt Real Real.instLT ec70422_1646_1_84 (ec70422_1646_1_324 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4) ec70422_1646_1_38 (ec70422_1646_1_88 K) (Nat.add ec70422_1646_1_106 ec70422_1646_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70422_1646_1_247 K) ec70422_1646_1_106 ec70422_1646_1_107 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_1646_1_247 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (nat_lit 0) ec70422_1646_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70422_1646_1_247 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec70422_1646_1_38 (ec70422_1646_1_88 K) (nat_lit 1) K (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec70422_1646_1_240 K)) (ec70422_1646_1_637 n K hK)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_1646_1_247 K) K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_1646_1_65 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec70422_1646_1_38 (ec70422_1646_1_88 K) (nat_lit 1) K (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec70422_1646_1_240 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70422_1646_1_247 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_47 K) (ec70422_1646_1_45 K) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec70422_1646_1_47 K) (ec70422_1646_1_334 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70422_1646_1_839 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt ec70422_1646_1_84 (ec70422_1646_1_324 K) h)))))) (@Eq.refl Bool Bool.true)) (ec70422_1646_1_1822 n K I ec_h0 hn hi hK)))

variable [DecidableEq I] {A : Type} [Fintype A]

/-- With bounded chart degrees, get the simultaneous Witt representative
with error n⁻⁶ in length m+1 at scale m³ pᵐ. -/
theorem exists_chart_polynomial
    (hn : 10 ≤ n) (hi : Fintype.card I ≤ n) (ha : Fintype.card A ≤ n)
    {Z : MvPolynomial I ℤ} {N : A → I → MvPolynomial I ℤ}
    (dz : Z.totalDegree ≤ n) (dn : ∀ a i, (N a i).totalDegree ≤ n)
    (hz : Z ≠ 0) (hj : ∀ a, clearedJacobian Z (N a) ≠ 0)
    (hm : exp^[6] n ≤ m) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasChartPoly Z N (1 / n ^ 6) m (m ^ 3 * p ^ m) p := by
  have hb : 1 ≤ n + 1 := by linarith only [hn]
  have hd a i : (equations Z (N a) i).totalDegree ≤ n + 1 := by
    unfold equations
    refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    apply max_le
    · refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
      rw [totalDegree_X, Nat.cast_add, Nat.cast_one]
      exact add_le_add ((Nat.cast_le.mpr (totalDegree_rename_le ..)).trans dz) le_rfl
    · exact ((Nat.cast_le.mpr (totalDegree_rename_le ..)).trans (dn a i)).trans
        (le_add_of_nonneg_right zero_le_one)
  have hA : Fintype.card A ≤ generatorBound ⌊n⌋₊ := by
    refine (Nat.le_floor ha).trans (le_trans ?_ (square_le_generatorBound _))
    rw [sq]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h := exists_common_chart_generators (Nat.le_floor hi) (Nat.le_floor ha)
    (Nat.le_floor dz) (fun a i => Nat.le_floor (dn a i)) hz hj hb
  filter_upwards [h] with p hp
  intro inst
  let R := FractionRing (MvPolynomial I (ZMod p))
  let u := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) R
  have hu : Function.Injective u := IsFractionRing.injective _ _
  obtain ⟨G, hG, hclear, hc⟩ := hp R u hu
  choose l hl hcharts using hc
  obtain ⟨he, he1, he2, he3⟩ := margins hn hi (tower_room hn)
  exact certificate Z N _ hb hd _ _ _ he he1 he2 he3 u hu l hclear hcharts _
    hG hA hl implicitWittTransition (census hn hi hm p inst.out.pos)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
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

@[reducible] noncomputable def ec97860_945_1_70 :
    Nat :=
  ec97860_945_1_57 ec97860_945_1_12

@[reducible] noncomputable def ec97860_945_1_71 :
    Nat :=
  ec97860_945_1_58 ec97860_945_1_12

@[reducible] noncomputable def ec97860_945_1_75 :
    Nat :=
  ec97860_945_1_58 ec97860_945_1_18

@[reducible] noncomputable def ec97860_945_1_76 :
    Nat :=
  Nat.add ec97860_945_1_70 (nat_lit 0)

@[reducible] noncomputable def ec97860_945_1_81 :
    Nat :=
  ec97860_945_1_58 ec97860_945_1_36

@[reducible] noncomputable def ec97860_945_1_83 :
    Nat :=
  Nat.mul (nat_lit 14) ec97860_945_1_75

@[reducible] noncomputable def ec97860_945_1_84 :
    Nat :=
  ec97860_945_1_11 ec97860_945_1_76

@[reducible] noncomputable def ec97860_945_1_99 :
    Nat :=
  Nat.add ec97860_945_1_73 ec97860_945_1_81

@[reducible] noncomputable def ec97860_945_1_110 :
    Nat :=
  ec97860_945_1_11 ec97860_945_1_99

end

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
@[reducible] noncomputable def ec27162_8072_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec27162_8072_1_40

omit g in
@[reducible] noncomputable def ec27162_8072_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_99

omit g in
@[reducible] noncomputable def ec27162_8072_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec27162_8072_1_72

omit g in
@[reducible] noncomputable def ec27162_8072_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_8072_1_65

omit g in
@[reducible] noncomputable def ec27162_8072_1_228 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec27162_8072_1_46

omit g in
@[reducible] noncomputable def ec27162_8072_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_205

omit g in
@[reducible] noncomputable def ec27162_8072_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176

omit g in
@[reducible] noncomputable def ec27162_8072_1_295 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_176 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec27162_8072_1_176

omit g in
@[reducible] noncomputable def ec27162_8072_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) ec27162_8072_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234

omit g in
@[reducible] noncomputable def ec27162_8072_1_327 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_205) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec27162_8072_1_205

omit g in
@[reducible] noncomputable def ec27162_8072_1_490 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_289

omit g in
@[reducible] noncomputable def ec27162_8072_1_502 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_290 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_8072_1_290

omit g in
@[reducible] noncomputable def ec27162_8072_1_538 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_289) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec27162_8072_1_289

omit g in
@[reducible] noncomputable def ec27162_8072_1_590 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_8072_1_176 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  fun (B : Real) ↦ ec27162_8072_1_295 (ec27162_8072_1_109 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_601 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec27162_8072_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18114572))

omit g in
@[reducible] noncomputable def ec27162_8072_1_606 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g in
@[reducible] noncomputable def ec27162_8072_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3298613220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3298613220) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3298613220) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3298613220))

omit g in
@[reducible] noncomputable def ec27162_8072_1_625 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

omit g in
@[reducible] noncomputable def ec27162_8072_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4255844))

omit g in
@[reducible] noncomputable def ec27162_8072_1_630 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1962504))

omit g in
@[reducible] noncomputable def ec27162_8072_1_631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 661572))

omit g in
@[reducible] noncomputable def ec27162_8072_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit g in
@[reducible] noncomputable def ec27162_8072_1_643 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26532))

omit g in
@[reducible] noncomputable def ec27162_8072_1_644 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) ec27162_8072_1_490 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490

omit g in
@[reducible] noncomputable def ec27162_8072_1_649 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88616))

omit g in
@[reducible] noncomputable def ec27162_8072_1_651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3084))

omit g in
@[reducible] noncomputable def ec27162_8072_1_653 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7236224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7236224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7236224) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7236224))

omit g in
@[reducible] noncomputable def ec27162_8072_1_656 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700))

omit g in
@[reducible] noncomputable def ec27162_8072_1_657 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235556982788))

omit g in
@[reducible] noncomputable def ec27162_8072_1_658 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12968))

omit g in
@[reducible] noncomputable def ec27162_8072_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33960960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33960960) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33960960) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33960960))

omit g in
@[reducible] noncomputable def ec27162_8072_1_664 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 34068))

omit g in
@[reducible] noncomputable def ec27162_8072_1_669 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit g in
@[reducible] noncomputable def ec27162_8072_1_670 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2186836))

omit g in
@[reducible] noncomputable def ec27162_8072_1_674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996273704972))

omit g in
@[reducible] noncomputable def ec27162_8072_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit g in
@[reducible] noncomputable def ec27162_8072_1_683 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000044) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000044))

omit g in
@[reducible] noncomputable def ec27162_8072_1_686 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33924))

omit g in
@[reducible] noncomputable def ec27162_8072_1_687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114680) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18114680))

omit g in
@[reducible] noncomputable def ec27162_8072_1_688 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3221224979734946254848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3221224979734946254848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3221224979734946254848) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3221224979734946254848))

omit g in
@[reducible] noncomputable def ec27162_8072_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec27162_8072_1_699 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526336) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526336) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235552526336))

omit g in
@[reducible] noncomputable def ec27162_8072_1_700 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14148703232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14148703232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14148703232) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14148703232))

omit g in
@[reducible] noncomputable def ec27162_8072_1_709 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5179720))

omit g in
@[reducible] noncomputable def ec27162_8072_1_712 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 335240))

omit g in
@[reducible] noncomputable def ec27162_8072_1_719 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11413922895607785104400))

omit g in
@[reducible] noncomputable def ec27162_8072_1_723 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235552526344))

omit g in
@[reducible] noncomputable def ec27162_8072_1_724 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14724))

omit g in
@[reducible] noncomputable def ec27162_8072_1_727 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12808))

omit g in
@[reducible] noncomputable def ec27162_8072_1_733 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996273705012))

omit g in
@[reducible] noncomputable def ec27162_8072_1_741 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec27162_8072_1_266 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit g in
@[reducible] noncomputable def ec27162_8072_1_745 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18114612))

omit g in
@[reducible] noncomputable def ec27162_8072_1_746 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996273705080))

omit g in
@[reducible] noncomputable def ec27162_8072_1_747 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit g in
@[reducible] noncomputable def ec27162_8072_1_749 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22356520))

omit g in
@[reducible] noncomputable def ec27162_8072_1_753 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 170393600068157400646144396))

omit g in
@[reducible] noncomputable def ec27162_8072_1_759 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit g in
@[reducible] noncomputable def ec27162_8072_1_934 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) (nat_lit 1)) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) (nat_lit 1) (ec27162_8072_1_551 H B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 562949953421314000000003600))

omit g in
@[reducible] noncomputable def ec27162_8072_1_935 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) (nat_lit 1)) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) (nat_lit 1) (ec27162_8072_1_551 H B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1604584448))

omit g in
@[reducible] noncomputable def ec27162_8072_1_1062 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000044) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000044) ec27162_8072_1_54) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000044) ec27162_8072_1_54 B ec27162_8072_1_683

omit g in
@[reducible] noncomputable def ec27162_8072_1_1111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26532) ec27162_8072_1_23) :=
  fun (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26532) ec27162_8072_1_23 (ec27162_8072_1_108 H) ec27162_8072_1_643

omit g in
@[reducible] noncomputable def ec27162_8072_1_1119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_16) :=
  fun (K : Real) ↦ ec27162_8072_1_173 (ec27162_8072_1_111 K) ec27162_8072_1_606

omit g in
@[reducible] noncomputable def ec27162_8072_1_1143 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec27162_8072_1_79) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec27162_8072_1_79 (ec27162_8072_1_111 K) (ec27162_8072_1_741 K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1144 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1962504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1962504) ec27162_8072_1_94) :=
  fun (H : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1962504) ec27162_8072_1_94 (ec27162_8072_1_108 H) ec27162_8072_1_630

omit g in
@[reducible] noncomputable def ec27162_8072_1_1146 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_16) :=
  fun (B : Real) ↦ ec27162_8072_1_173 (ec27162_8072_1_109 B) ec27162_8072_1_606

omit g in
@[reducible] noncomputable def ec27162_8072_1_1152 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_21) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_21 (ec27162_8072_1_109 B) ec27162_8072_1_753

omit g in
@[reducible] noncomputable def ec27162_8072_1_1159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec27162_8072_1_72) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec27162_8072_1_72 ec27162_8072_1_144 ec27162_8072_1_727

omit g in
@[reducible] noncomputable def ec27162_8072_1_1161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec27162_8072_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) ec27162_8072_1_40 ec27162_8072_1_135 ec27162_8072_1_649

omit g in
@[reducible] noncomputable def ec27162_8072_1_1162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_8072_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec27162_8072_1_65 ec27162_8072_1_141 ec27162_8072_1_682

omit g in
@[reducible] noncomputable def ec27162_8072_1_1163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_99) :=
  ec27162_8072_1_172 ec27162_8072_1_137 ec27162_8072_1_642

omit g in
@[reducible] noncomputable def ec27162_8072_1_1164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec27162_8072_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) ec27162_8072_1_46 ec27162_8072_1_151 ec27162_8072_1_664

omit g in
@[reducible] noncomputable def ec27162_8072_1_1165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_99) :=
  ec27162_8072_1_172 ec27162_8072_1_148 ec27162_8072_1_642

omit g in
@[reducible] noncomputable def ec27162_8072_1_1166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_16) :=
  ec27162_8072_1_173 ec27162_8072_1_148 ec27162_8072_1_606

omit g in
@[reducible] noncomputable def ec27162_8072_1_1231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2186836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2186836) ec27162_8072_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2186836) ec27162_8072_1_10 ec27162_8072_1_416 ec27162_8072_1_670

omit g in
@[reducible] noncomputable def ec27162_8072_1_1232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22356520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22356520) ec27162_8072_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22356520) ec27162_8072_1_13 ec27162_8072_1_416 ec27162_8072_1_749

omit g in
@[reducible] noncomputable def ec27162_8072_1_1234 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5179720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5179720) ec27162_8072_1_120) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5179720) ec27162_8072_1_120 ec27162_8072_1_416 ec27162_8072_1_709

omit g in
@[reducible] noncomputable def ec27162_8072_1_1235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12968) ec27162_8072_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12968) ec27162_8072_1_18 ec27162_8072_1_416 ec27162_8072_1_658

omit g in
@[reducible] noncomputable def ec27162_8072_1_1236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 335240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 335240) ec27162_8072_1_90) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 335240) ec27162_8072_1_90 ec27162_8072_1_416 ec27162_8072_1_712

omit g in
@[reducible] noncomputable def ec27162_8072_1_1238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33924) ec27162_8072_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33924) ec27162_8072_1_17 ec27162_8072_1_416 ec27162_8072_1_686

omit g in
@[reducible] noncomputable def ec27162_8072_1_1245 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_52 ec27162_8072_1_276 (ec27162_8072_1_934 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1261 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1604584448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1604584448) ec27162_8072_1_30) :=
  fun (H B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1604584448) ec27162_8072_1_30 ec27162_8072_1_276 (ec27162_8072_1_935 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1307 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114572) ec27162_8072_1_29) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114572) ec27162_8072_1_29 (ec27162_8072_1_769 H K) ec27162_8072_1_604

omit g in
@[reducible] noncomputable def ec27162_8072_1_1311 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273704972) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273704972) ec27162_8072_1_64) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273704972) ec27162_8072_1_64 (ec27162_8072_1_769 H K) ec27162_8072_1_674

omit g in
@[reducible] noncomputable def ec27162_8072_1_1319 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  fun (H K : Real) ↦ ec27162_8072_1_295 (ec27162_8072_1_108 H) (ec27162_8072_1_1119 K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1325 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_8072_1_176) :=
  fun (B K : Real) ↦ ec27162_8072_1_590 B (ec27162_8072_1_1119 K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1344 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) ec27162_8072_1_36 (ec27162_8072_1_943 H K) ec27162_8072_1_745

omit g in
@[reducible] noncomputable def ec27162_8072_1_1350 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3084) ec27162_8072_1_73 (ec27162_8072_1_928 H K) ec27162_8072_1_651

omit g in
@[reducible] noncomputable def ec27162_8072_1_1352 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705012) ec27162_8072_1_6 (ec27162_8072_1_943 H K) ec27162_8072_1_733

omit g in
@[reducible] noncomputable def ec27162_8072_1_1354 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14724) ec27162_8072_1_84 (ec27162_8072_1_928 H K) ec27162_8072_1_724

omit g in
@[reducible] noncomputable def ec27162_8072_1_1358 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_5) :=
  fun (H c : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_5 (ec27162_8072_1_946 H c) ec27162_8072_1_629

omit g in
@[reducible] noncomputable def ec27162_8072_1_1361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_8072_1_225) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec27162_8072_1_225 ec27162_8072_1_147 ec27162_8072_1_1162

omit g in
@[reducible] noncomputable def ec27162_8072_1_1364 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_205) :=
  ec27162_8072_1_327 ec27162_8072_1_148 ec27162_8072_1_1163

omit g in
@[reducible] noncomputable def ec27162_8072_1_1366 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12808) ec27162_8072_1_210) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12808) ec27162_8072_1_210 ec27162_8072_1_147 ec27162_8072_1_1159

omit g in
@[reducible] noncomputable def ec27162_8072_1_1376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88616) ec27162_8072_1_198) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88616) ec27162_8072_1_198 ec27162_8072_1_137 ec27162_8072_1_1161

omit g in
@[reducible] noncomputable def ec27162_8072_1_1382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_8072_1_205) :=
  ec27162_8072_1_327 ec27162_8072_1_141 ec27162_8072_1_1165

omit g in
@[reducible] noncomputable def ec27162_8072_1_1385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 34068) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 34068) ec27162_8072_1_228) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 34068) ec27162_8072_1_228 ec27162_8072_1_135 ec27162_8072_1_1164

omit g in
@[reducible] noncomputable def ec27162_8072_1_1474 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (B : Real) ↦ ec27162_8072_1_20 (ec27162_8072_1_1343 B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec73979_3284_1_1451 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1321 g ι z star p hp U

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


