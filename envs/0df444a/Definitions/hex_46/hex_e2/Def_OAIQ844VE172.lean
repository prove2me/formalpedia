-- Prove2me | Definitions.hex_46.hex_e2.Def_OAIQ844VE172
-- name    : OAIQ844VE172
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:04:39.421488+00:00
-- url     : https://prove2.me/theorems/46e2317c-f518-546d-b034-0ef4123e32d7
-- title:
--   Definitions bundle OAIQ844VE172 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 266 declarations of OpenAI's Lean: 69 definitions and 197 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_209`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_218`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_220`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_237`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_267`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_287`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_309`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_330`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_348`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_360`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_362`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_396` and 29 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_DerivativeIdealIdentity`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealIdentity.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE148`, `OAIQ844VE149`, `OAIQ844VE150`, `OAIQ844VE151` and `OAIQ844VE152` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE187`, `OAIQ844VE189`, `OAIQ844VE190`, `OAIQ844VE191`, `OAIQ844VE194`, `OAIQ844VE195` and `OAIQ844VE196`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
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
import Definitions.hex_8c.hex_be.Def_OAIQ844VE148
import Definitions.hex_8b.hex_c8.Def_OAIQ844VE149
import Definitions.hex_56.hex_ce.Def_OAIQ844VE150
import Definitions.hex_ee.hex_3c.Def_OAIQ844VE151
import Definitions.hex_55.hex_70.Def_OAIQ844VE152

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec76064_2162_1_787 :
    Nat :=
  Nat.add ec76064_2162_1_598 ec76064_2162_1_480

omit [Fintype I] in
theorem ec76064_2162_1_1733 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) ec76064_2162_1_23 ec76064_2162_1_419 :=
  fun (R : Real) ↦ ec76064_2162_1_1198 R ec76064_2162_1_23 (ec76064_2162_1_491 R) ec76064_2162_1_419 (ec76064_2162_1_1635 R)

omit [Fintype I] in
theorem ec76064_2162_1_1785 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_204 (nat_lit 1)) :=
  fun (R : Real) ↦ ec76064_2162_1_1199 R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 103022656)) (ec76064_2162_1_1733 R)

omit [Fintype I] in
theorem ec76064_2162_1_2008 :
    ∀ (K M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) :=
  fun (K M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true M K hM' hM (ec76064_2162_1_2006 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2065 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 ec76064_2162_1_707) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M ec76064_2162_1_707 ec76064_2162_1_88 (ec76064_2162_1_1845 K b R M) (ec76064_2162_1_2029 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2101 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 ec76064_2162_1_703) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M ec76064_2162_1_703 ec76064_2162_1_91 (ec76064_2162_1_1840 K b R M) (ec76064_2162_1_2064 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2120 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_91)) ec76064_2162_1_1225 :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_2162_1_1907 K b R M) ec76064_2162_1_91 ec76064_2162_1_1225 (ec76064_2162_1_2102 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2121 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_2162_1_91)) (Nat.mul (nat_lit 1) ec76064_2162_1_1226) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1911 K b R M ec76064_2162_1_91 ec76064_2162_1_1226 (nat_lit 1) (ec76064_2162_1_2101 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2144 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) ec76064_2162_1_89 ec76064_2162_1_1191 → @Eq.{1} Real ec76064_2162_1_89 ec76064_2162_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1225 ec76064_2162_1_1191) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1917 K b R M ec76064_2162_1_118 ec76064_2162_1_89 ec76064_2162_1_1225 ec76064_2162_1_1191 (ec76064_2162_1_2120 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2145 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) ec76064_2162_1_1238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1237 ec76064_2162_1_1238) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_1907 K b R M) ec76064_2162_1_159 ec76064_2162_1_88 ec76064_2162_1_1237 ec76064_2162_1_1238 (ec76064_2162_1_2121 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2158 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1260 ec76064_2162_1_1277) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1914 K b R M (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) ec76064_2162_1_1260 ec76064_2162_1_1277 (ec76064_2162_1_1908 K b R M ec76064_2162_1_775 (ec76064_2162_1_827 K) (ec76064_2162_1_1876 K b R M) (ec76064_2162_1_2017 K b R M)) (ec76064_2162_1_1906 K b R M ec76064_2162_1_786 (ec76064_2162_1_660 K) (ec76064_2162_1_1887 K b R M) (ec76064_2162_1_2011 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2160 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 ec76064_2162_1_638) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M ec76064_2162_1_638 ec76064_2162_1_89 (ec76064_2162_1_1827 K b R M) (ec76064_2162_1_2130 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2161 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) ec76064_2162_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 ec76064_2162_1_638) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M ec76064_2162_1_638 ec76064_2162_1_89 (ec76064_2162_1_1827 K b R M) (ec76064_2162_1_2130 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2163 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1260 ec76064_2162_1_1277) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2158 K b R M (ec76064_2162_1_1550 K)

omit [Fintype I] in
theorem ec76064_2162_1_2192 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) ec76064_2162_1_834 ec76064_2162_1_1032 → @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1192 ec76064_2162_1_1032) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1917 K b R M ec76064_2162_1_89 ec76064_2162_1_834 ec76064_2162_1_1192 ec76064_2162_1_1032 (ec76064_2162_1_2160 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2193 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1541) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1541 Bool.false (nat_lit 127) (ec76064_2162_1_2163 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2214 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1568 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1555 ec76064_2162_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1555 ec76064_2162_1_1568 Bool.false Bool.false (ec76064_2162_1_2193 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2219 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 ec76064_2162_1_563) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M ec76064_2162_1_563 ec76064_2162_1_95 (ec76064_2162_1_1777 K b R M) (ec76064_2162_1_2199 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2221 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) ec76064_2162_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 ec76064_2162_1_563) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M ec76064_2162_1_563 ec76064_2162_1_95 (ec76064_2162_1_1777 K b R M) (ec76064_2162_1_2199 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2237 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) ec76064_2162_1_640 ec76064_2162_1_1020 → @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1143 ec76064_2162_1_1020) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1917 K b R M ec76064_2162_1_95 ec76064_2162_1_640 ec76064_2162_1_1143 ec76064_2162_1_1020 (ec76064_2162_1_2219 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2256 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_43 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 ec76064_2162_1_447) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M ec76064_2162_1_447 (ec76064_2162_1_43 M) (ec76064_2162_1_1578 R) (ec76064_2162_1_2241 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2261 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) (Nat.add ec76064_2162_1_598 ec76064_2162_1_480) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1742 K b R M) (ec76064_2162_1_702 K) ec76064_2162_1_262 ec76064_2162_1_598 ec76064_2162_1_480 (ec76064_2162_1_1749 K b R M (ec76064_2162_1_660 K) ec76064_2162_1_552 (nat_lit 16) (ec76064_2162_1_1744 K b R M ec76064_2162_1_205 (ec76064_2162_1_660 K) (ec76064_2162_1_1715 K b R M) (ec76064_2162_1_1743 K b R M))) (ec76064_2162_1_1749 K b R M ec76064_2162_1_150 ec76064_2162_1_367 (nat_lit 425) (ec76064_2162_1_1744 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892)) (ec76064_2162_1_1977 K b R M))) (ec76064_2162_1_2205 K hK)

omit [Fintype I] in
theorem ec76064_2162_1_2266 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) ec76064_2162_1_1313 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) (Nat.add ec76064_2162_1_787 ec76064_2162_1_1313) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_2162_1_1748 K b R M ec76064_2162_1_787 ec76064_2162_1_1313 Bool.false Bool.true (ec76064_2162_1_2261 K b R M hK)

omit [Fintype I] in
theorem ec76064_2162_1_2269 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (ec76064_2162_1_15 K) ec76064_2162_1_1300 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_43 M) (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1061 ec76064_2162_1_1300) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1912 K b R M (ec76064_2162_1_43 M) (ec76064_2162_1_15 K) ec76064_2162_1_1061 ec76064_2162_1_1300 (ec76064_2162_1_2256 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2270 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_2162_1_88) (Nat.mul (nat_lit 256) ec76064_2162_1_1309) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1969 K b R M ec76064_2162_1_88 ec76064_2162_1_1309 (nat_lit 256) (ec76064_2162_1_2252 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2273 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) ec76064_2162_1_834 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 ec76064_2162_1_389) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M ec76064_2162_1_389 ec76064_2162_1_834 (ec76064_2162_1_1405 R) (ec76064_2162_1_2254 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2286 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) ec76064_2162_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 ec76064_2162_1_264) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M ec76064_2162_1_264 ec76064_2162_1_640 (ec76064_2162_1_1264 R) (ec76064_2162_1_2271 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2294 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_91)) ec76064_2162_1_1303 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1962 K b R M ec76064_2162_1_91 ec76064_2162_1_1303 (ec76064_2162_1_2282 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2295 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_2162_1_91)) (Nat.mul (nat_lit 1) ec76064_2162_1_1295) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1961 K b R M ec76064_2162_1_91 ec76064_2162_1_1295 (nat_lit 1) (ec76064_2162_1_2283 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2310 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_43 M) (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1061 ec76064_2162_1_1300) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2269 K b R M (ec76064_2162_1_1990 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2324 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_89 ec76064_2162_1_1268 → @Eq.{1} Real ec76064_2162_1_89 ec76064_2162_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1303 ec76064_2162_1_1268) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M ec76064_2162_1_118 ec76064_2162_1_89 ec76064_2162_1_1303 ec76064_2162_1_1268 (ec76064_2162_1_2294 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2325 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) ec76064_2162_1_1310 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1314 ec76064_2162_1_1310) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1967 K b R M ec76064_2162_1_159 ec76064_2162_1_88 ec76064_2162_1_1314 ec76064_2162_1_1310 (ec76064_2162_1_2295 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2328 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) ec76064_2162_1_75 ec76064_2162_1_379 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1909 K b R M ec76064_2162_1_75 ec76064_2162_1_634 ec76064_2162_1_379 (ec76064_2162_1_2314 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2332 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_251) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_59) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_59 ec76064_2162_1_251 ec76064_2162_1_387 (ec76064_2162_1_2319 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2333 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_59 ec76064_2162_1_387 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_59 ec76064_2162_1_251 ec76064_2162_1_387 (ec76064_2162_1_2319 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2337 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_2162_1_634)) (Nat.mul (nat_lit 594) ec76064_2162_1_935) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1931 K b R M ec76064_2162_1_634 ec76064_2162_1_935 (nat_lit 594) (ec76064_2162_1_2317 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2341 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1237 ec76064_2162_1_1238) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2145 K b R M (ec76064_2162_1_2065 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2350 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40368)) (ec76064_2162_1_2328 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2351 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1908 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40368)) (ec76064_2162_1_2328 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2355 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 91632)) (ec76064_2162_1_2333 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2356 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 91632)) (ec76064_2162_1_2333 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2360 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq.{1} Real ec76064_2162_1_251 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_918 (nat_lit 0)) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1925 K b R M ec76064_2162_1_251 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_918 (nat_lit 0) (ec76064_2162_1_2332 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2363 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) ec76064_2162_1_148 ec76064_2162_1_1242 → @LE.le.{0} Real Real.instLE ec76064_2162_1_676 ec76064_2162_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_991 ec76064_2162_1_1242) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1933 K b R M ec76064_2162_1_676 ec76064_2162_1_148 ec76064_2162_1_991 ec76064_2162_1_1242 (ec76064_2162_1_2337 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2364 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) ec76064_2162_1_95 ec76064_2162_1_1144 → @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1519 ec76064_2162_1_1144) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1917 K b R M ec76064_2162_1_417 ec76064_2162_1_95 ec76064_2162_1_1519 ec76064_2162_1_1144 (ec76064_2162_1_2341 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2368 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) ec76064_2162_1_634 ec76064_2162_1_921 → @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_901 ec76064_2162_1_921) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1917 K b R M ec76064_2162_1_150 ec76064_2162_1_634 ec76064_2162_1_901 ec76064_2162_1_921 (ec76064_2162_1_2351 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2369 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_251 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_918 (nat_lit 0)) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2360 K b R M (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_1924 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2370 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_918 (nat_lit 0)) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2369 K b R M (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_2372 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_834 ec76064_2162_1_1209 → @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1274 ec76064_2162_1_1209) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M ec76064_2162_1_89 ec76064_2162_1_834 ec76064_2162_1_1274 ec76064_2162_1_1209 (ec76064_2162_1_2347 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2373 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) ec76064_2162_1_634 ec76064_2162_1_938 → @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_897 ec76064_2162_1_938) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1928 K b R M ec76064_2162_1_150 ec76064_2162_1_634 ec76064_2162_1_897 ec76064_2162_1_938 (ec76064_2162_1_2356 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2381 :
    ∀ (K b R M : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add (nat_lit 0) ec76064_2162_1_898) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1915 K b R M OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_898 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1907 K b R M)) (ec76064_2162_1_2350 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2382 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add (nat_lit 0) ec76064_2162_1_898) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2381 K b R M OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_2162_1_2383 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1061 ec76064_2162_1_1300) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2310 K b R M (ec76064_2162_1_2008 K M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2384 :
    ∀ (K b R M : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add (nat_lit 0) ec76064_2162_1_896) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1926 K b R M OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_896 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1924 K b R M)) (ec76064_2162_1_2355 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2385 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add (nat_lit 0) ec76064_2162_1_896) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2384 K b R M OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_2162_1_2386 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_934) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_934 Bool.false (nat_lit 255) (ec76064_2162_1_2370 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2394 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 2037)) ec76064_2162_1_926) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_926 Bool.true (nat_lit 2037) (ec76064_2162_1_2382 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2395 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 4925)) ec76064_2162_1_923) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_923 Bool.true (nat_lit 4925) (ec76064_2162_1_2385 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2396 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1496) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1496 Bool.false (nat_lit 127) (ec76064_2162_1_2383 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2399 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1006 ec76064_2162_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1006 ec76064_2162_1_1714 Bool.false Bool.false (ec76064_2162_1_2386 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2407 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_89 ec76064_2162_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1225 ec76064_2162_1_1191) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2144 K b R M (ec76064_2162_1_2161 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2408 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1225 ec76064_2162_1_1191) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2407 K b R M ec76064_2162_1_21

omit [Fintype I] in
theorem ec76064_2162_1_2411 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_948 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1514 ec76064_2162_1_948) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1514 ec76064_2162_1_948 Bool.false Bool.true (ec76064_2162_1_2396 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2413 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1555 ec76064_2162_1_1568) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2214 K b R M (ec76064_2162_1_2109 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2415 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1475) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1475 Bool.false (nat_lit 127) (ec76064_2162_1_2408 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2416 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_640 ec76064_2162_1_1194 → @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1249 ec76064_2162_1_1194) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M ec76064_2162_1_95 ec76064_2162_1_640 ec76064_2162_1_1249 ec76064_2162_1_1194 (ec76064_2162_1_2402 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2458 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1192 ec76064_2162_1_1032) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2192 K b R M (ec76064_2162_1_2273 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2459 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1192 ec76064_2162_1_1032) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2458 K b R M ec76064_2162_1_1398

omit [Fintype I] in
theorem ec76064_2162_1_2464 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE ec76064_2162_1_676 ec76064_2162_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_991 ec76064_2162_1_1242) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2363 K b R M (ec76064_2162_1_2089 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2465 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_991 ec76064_2162_1_1242) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2464 K b R M ec76064_2162_1_442

omit [Fintype I] in
theorem ec76064_2162_1_2468 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1438) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1438 Bool.false (nat_lit 127) (ec76064_2162_1_2459 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2479 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 6)) ec76064_2162_1_1451) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1451 Bool.false (nat_lit 6) (ec76064_2162_1_2465 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2481 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1780 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1448 ec76064_2162_1_1780) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1448 ec76064_2162_1_1780 Bool.false Bool.false (ec76064_2162_1_2468 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2490 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_950 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1460 ec76064_2162_1_950) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1460 ec76064_2162_1_950 Bool.false Bool.true (ec76064_2162_1_2479 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2493 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1143 ec76064_2162_1_1020) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2237 K b R M (ec76064_2162_1_2286 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2494 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1143 ec76064_2162_1_1020) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2493 K b R M ec76064_2162_1_705

omit [Fintype I] in
theorem ec76064_2162_1_2503 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 767)) ec76064_2162_1_1416) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1416 Bool.false (nat_lit 767) (ec76064_2162_1_2494 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2515 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1519 ec76064_2162_1_1144) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2364 K b R M (ec76064_2162_1_2221 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2516 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_2162_1_634)) (Nat.mul (nat_lit 594) ec76064_2162_1_1042) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1961 K b R M ec76064_2162_1_634 ec76064_2162_1_1042 (nat_lit 594) (ec76064_2162_1_2506 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2518 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1519 ec76064_2162_1_1144) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2515 K b R M ec76064_2162_1_438

omit [Fintype I] in
theorem ec76064_2162_1_2519 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_91 ec76064_2162_1_1303 → @Eq.{1} Real ec76064_2162_1_91 ec76064_2162_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1042 ec76064_2162_1_1303) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M ec76064_2162_1_634 ec76064_2162_1_91 ec76064_2162_1_1042 ec76064_2162_1_1303 (ec76064_2162_1_2506 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2520 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1314 ec76064_2162_1_1310) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2325 K b R M (ec76064_2162_1_2251 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2525 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 767)) ec76064_2162_1_1657) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1657 Bool.false (nat_lit 767) (ec76064_2162_1_2518 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2529 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_148 ec76064_2162_1_1320 → @LE.le.{0} Real Real.instLE ec76064_2162_1_676 ec76064_2162_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1059 ec76064_2162_1_1320) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1964 K b R M ec76064_2162_1_676 ec76064_2162_1_148 ec76064_2162_1_1059 ec76064_2162_1_1320 (ec76064_2162_1_2516 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2530 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_95 ec76064_2162_1_1248 → @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1596 ec76064_2162_1_1248) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1968 K b R M ec76064_2162_1_417 ec76064_2162_1_95 ec76064_2162_1_1596 ec76064_2162_1_1248 (ec76064_2162_1_2520 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2532 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1662 ec76064_2162_1_1483) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1662 ec76064_2162_1_1483 Bool.false Bool.false (ec76064_2162_1_2525 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2541 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_89 ec76064_2162_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1303 ec76064_2162_1_1268) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2324 K b R M (ec76064_2162_1_2348 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2542 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1303 ec76064_2162_1_1268) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2541 K b R M ec76064_2162_1_21

omit [Fintype I] in
theorem ec76064_2162_1_2545 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_897 ec76064_2162_1_938) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2373 K b R M (ec76064_2162_1_2318 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2546 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_897 ec76064_2162_1_938) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2545 K b R M ec76064_2162_1_783

omit [Fintype I] in
theorem ec76064_2162_1_2548 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_2162_1_1563) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1563 Bool.false (nat_lit 131071) (ec76064_2162_1_2542 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2550 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_634 ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_901 ec76064_2162_1_921) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2368 K b R M (ec76064_2162_1_2327 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2551 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_901 ec76064_2162_1_921) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2550 K b R M ec76064_2162_1_783

omit [Fintype I] in
theorem ec76064_2162_1_2553 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 4925)) ec76064_2162_1_1342) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1342 Bool.false (nat_lit 4925) (ec76064_2162_1_2546 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2555 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 2037)) ec76064_2162_1_1339) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1339 Bool.false (nat_lit 2037) (ec76064_2162_1_2551 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2556 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1735 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1582 ec76064_2162_1_1735) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1582 ec76064_2162_1_1735 Bool.false Bool.false (ec76064_2162_1_2548 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2557 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1554 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1359 ec76064_2162_1_1554) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1359 ec76064_2162_1_1554 Bool.false Bool.false (ec76064_2162_1_2553 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2558 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1593 ec76064_2162_1_1426) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2080 K b R M (ec76064_2162_1_2503 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2560 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1349 ec76064_2162_1_1756) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1349 ec76064_2162_1_1756 Bool.false Bool.false (ec76064_2162_1_2555 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2565 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1819 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1734 ec76064_2162_1_1819) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1734 ec76064_2162_1_1819 Bool.false Bool.false (ec76064_2162_1_2558 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2568 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1514 ec76064_2162_1_948) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2411 K b R M hK hM hM' (ec76064_2162_1_2394 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2571 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1799 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1643 ec76064_2162_1_1799) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1643 ec76064_2162_1_1799 Bool.true Bool.false (ec76064_2162_1_2568 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2572 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1274 ec76064_2162_1_1209) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2372 K b R M (ec76064_2162_1_2443 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2573 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1274 ec76064_2162_1_1209) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2572 K b R M ec76064_2162_1_1398

omit [Fintype I] in
theorem ec76064_2162_1_2576 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_2162_1_1522) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1522 Bool.false (nat_lit 131071) (ec76064_2162_1_2573 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2577 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1709 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1532 ec76064_2162_1_1709) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1532 ec76064_2162_1_1709 Bool.false Bool.false (ec76064_2162_1_2576 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2579 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_91 ec76064_2162_1_634 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1042 ec76064_2162_1_1303) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2519 K b R M (ec76064_2162_1_2282 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2580 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1042 ec76064_2162_1_1303) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2579 K b R M (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] in
theorem ec76064_2162_1_2582 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1249 ec76064_2162_1_1194) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2416 K b R M (ec76064_2162_1_2448 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2583 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1249 ec76064_2162_1_1194) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2582 K b R M ec76064_2162_1_705

omit [Fintype I] in
theorem ec76064_2162_1_2584 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE ec76064_2162_1_676 ec76064_2162_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1059 ec76064_2162_1_1320) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2529 K b R M (ec76064_2162_1_2270 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2585 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1059 ec76064_2162_1_1320) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2584 K b R M ec76064_2162_1_442

omit [Fintype I] in
theorem ec76064_2162_1_2587 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 786431)) ec76064_2162_1_1482) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1482 Bool.false (nat_lit 786431) (ec76064_2162_1_2580 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2588 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 917503)) ec76064_2162_1_1497) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1497 Bool.false (nat_lit 917503) (ec76064_2162_1_2583 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2589 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 3583)) ec76064_2162_1_1520) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1520 Bool.false (nat_lit 3583) (ec76064_2162_1_2585 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2590 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1499 ec76064_2162_1_1530) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1499 ec76064_2162_1_1530 Bool.false Bool.false (ec76064_2162_1_2587 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2591 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1460 ec76064_2162_1_950) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2490 K b R M (ec76064_2162_1_2395 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2592 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1793 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1513 ec76064_2162_1_1793) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1513 ec76064_2162_1_1793 Bool.false Bool.false (ec76064_2162_1_2588 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2593 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1359 ec76064_2162_1_1554) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2557 K b R M (ec76064_2162_1_2195 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2595 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1752 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1622 ec76064_2162_1_1752) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1622 ec76064_2162_1_1752 Bool.true Bool.false (ec76064_2162_1_2591 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2603 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1596 ec76064_2162_1_1248) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2530 K b R M (ec76064_2162_1_2403 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2604 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1596 ec76064_2162_1_1248) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2603 K b R M ec76064_2162_1_438

omit [Fintype I] in
theorem ec76064_2162_1_2606 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 917503)) ec76064_2162_1_1704) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1704 Bool.false (nat_lit 917503) (ec76064_2162_1_2604 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2607 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1662 ec76064_2162_1_1483) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2532 K b R M (ec76064_2162_1_2415 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2617 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1349 ec76064_2162_1_1756) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2560 K b R M (ec76064_2162_1_2413 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2653 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1006 ec76064_2162_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2399 K b R M (ec76064_2162_1_2593 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2665 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1448 ec76064_2162_1_1780) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2481 K b R M (ec76064_2162_1_2607 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2671 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1499 ec76064_2162_1_1530) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2590 K b R M (ec76064_2162_1_2589 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2672 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1532 ec76064_2162_1_1709) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2577 K b R M (ec76064_2162_1_2606 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2673 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1643 ec76064_2162_1_1799) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2571 K b R M hK hM hM' (ec76064_2162_1_2617 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2674 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1843 ec76064_2162_1_1875) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1843 ec76064_2162_1_1875 Bool.true Bool.false (ec76064_2162_1_2673 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2676 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1622 ec76064_2162_1_1752) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2595 K b R M (ec76064_2162_1_2653 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2677 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1822 ec76064_2162_1_1882) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1822 ec76064_2162_1_1882 Bool.true Bool.false (ec76064_2162_1_2676 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2678 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1734 ec76064_2162_1_1819) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2565 K b R M (ec76064_2162_1_2665 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2681 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1582 ec76064_2162_1_1735) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2556 K b R M (ec76064_2162_1_2671 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2682 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1513 ec76064_2162_1_1793) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2592 K b R M (ec76064_2162_1_2672 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2683 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1814 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1834 ec76064_2162_1_1814) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1834 ec76064_2162_1_1814 Bool.false Bool.false (ec76064_2162_1_2682 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2685 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1843 ec76064_2162_1_1875) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2674 K b R M hK hM hM' (ec76064_2162_1_2678 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2686 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1970 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1951 ec76064_2162_1_1970) (Bool.or Bool.true Bool.true) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1951 ec76064_2162_1_1970 Bool.true Bool.true (ec76064_2162_1_2685 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2688 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1822 ec76064_2162_1_1882) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2677 K b R M (ec76064_2162_1_2675 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2689 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1971 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1945 ec76064_2162_1_1971) (Bool.or Bool.true Bool.true) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1945 ec76064_2162_1_1971 Bool.true Bool.true (ec76064_2162_1_2688 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2690 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1834 ec76064_2162_1_1814) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2683 K b R M (ec76064_2162_1_2681 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2691 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1944 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1902 ec76064_2162_1_1944) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1902 ec76064_2162_1_1944 Bool.false Bool.true (ec76064_2162_1_2690 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2719 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → ec76064_2162_1_103 (ec76064_2162_1_1164 K b R) ec76064_2162_1_802 :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2664 K b R hK hb hb' hR (ec76064_2162_1_2718 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2720 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) (ec76064_2162_1_1164 K b R) ec76064_2162_1_802) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec76064_2162_1_1164 K b R) ec76064_2162_1_802 (ec76064_2162_1_2719 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2721 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) ec76064_2162_1_596 → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec76064_2162_1_596 (ec76064_2162_1_1414 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ @Mathlib.Tactic.Linarith.mul_nonpos.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec76064_2162_1_1414 K b R) ec76064_2162_1_596 (ec76064_2162_1_2720 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2722 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) ec76064_2162_1_596 (ec76064_2162_1_1414 K b R)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2721 K b R hK hb hb' hR hR' ec76064_2162_1_1431

omit [Fintype I] in
theorem ec76064_2162_1_2723 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_673 ec76064_2162_1_689) Bool.false :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1769 K b R) (ec76064_2162_1_1164 K b R) ec76064_2162_1_819 ec76064_2162_1_673 ec76064_2162_1_689 (ec76064_2162_1_1767 K b R ec76064_2162_1_186 (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1417 K b R) (ec76064_2162_1_1984 K b R)) (ec76064_2162_1_1768 K b R ec76064_2162_1_305 ec76064_2162_1_819 (ec76064_2162_1_1636 K b R) (ec76064_2162_1_1972 K b R)) (ec76064_2162_1_2719 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2724 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → ec76064_2162_1_173 (ec76064_2162_1_1691 K b R) ec76064_2162_1_434 :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ @Eq.mp.{0} (ec76064_2162_1_173 (ec76064_2162_1_1521 K b R) ec76064_2162_1_434) (ec76064_2162_1_173 (ec76064_2162_1_1691 K b R) ec76064_2162_1_434) (@ec76064_2162_1_11 (ec76064_2162_1_1521 K b R) (ec76064_2162_1_1691 K b R) (fun (_a : Real) ↦ ec76064_2162_1_173 _a ec76064_2162_1_434) (@ec76064_2162_1_42 (ec76064_2162_1_1414 K b R) (ec76064_2162_1_1505 K b R) ec76064_2162_1_652 (ec76064_2162_1_1691 K b R) (@Eq.trans.{1} Real (ec76064_2162_1_1414 K b R) (ec76064_2162_1_1505 K b R) (ec76064_2162_1_1505 K b R) (ec76064_2162_1_1390 (ec76064_2162_1_1275 K b R) ec76064_2162_1_1806) (ec76064_2162_1_1466 (ec76064_2162_1_1275 K b R) ec76064_2162_1_1830)) (@ec76064_2162_1_754 (ec76064_2162_1_1164 K b R) ec76064_2162_1_1180 (ec76064_2162_1_1553 K b R) ec76064_2162_1_1107 (@ec76064_2162_1_754 (ec76064_2162_1_1029 K b R) R (ec76064_2162_1_1355 K b R) (ec76064_2162_1_881 R) (ec76064_2162_1_1377 K b R) (ec76064_2162_1_936 R)) ec76064_2162_1_1947))) (ec76064_2162_1_2722 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2725 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.mul (Nat.succ (nat_lit 1)) ec76064_2162_1_1017) Bool.false :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1775 K b R ec76064_2162_1_1017 Bool.false (nat_lit 1) (ec76064_2162_1_2723 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2726 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) ec76064_2162_1_1335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_1044 ec76064_2162_1_1335) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1772 K b R ec76064_2162_1_1044 ec76064_2162_1_1335 Bool.false Bool.false (ec76064_2162_1_2725 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2727 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_1044 ec76064_2162_1_1335) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2726 K b R hK hb hb' hR hR' (ec76064_2162_1_1775 K b R ec76064_2162_1_1321 Bool.false (nat_lit 1) (ec76064_2162_1_1776 K b R (ec76064_2162_1_1052 K b R) (ec76064_2162_1_1164 K b R) ec76064_2162_1_1137 ec76064_2162_1_665 (ec76064_2162_1_1774 K b R (ec76064_2162_1_1029 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R) ec76064_2162_1_711 ec76064_2162_1_741 (ec76064_2162_1_1767 K b R ec76064_2162_1_411 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1688 K b R) (ec76064_2162_1_1901 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_2162_1_1769 K b R) R ec76064_2162_1_741 (ec76064_2162_1_1768 K b R ec76064_2162_1_467 R (ec76064_2162_1_1750 K b R) (ec76064_2162_1_1770 K b R)))) (ec76064_2162_1_1768 K b R ec76064_2162_1_186 (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1417 K b R) (ec76064_2162_1_1984 K b R)) (ec76064_2162_1_1048 K b R)))

omit [Fintype I] in
theorem ec76064_2162_1_2728 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_589 ec76064_2162_1_1525) (Bool.or Bool.true Bool.false) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1772 K b R ec76064_2162_1_589 ec76064_2162_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1769 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_556 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1769 K b R)) (ec76064_2162_1_2001 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec76064_2162_1_2727 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2729 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) ec76064_2162_1_1652 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_1589 ec76064_2162_1_1652) (Bool.or Bool.true Bool.false) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1772 K b R ec76064_2162_1_1589 ec76064_2162_1_1652 Bool.true Bool.false (ec76064_2162_1_2728 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2730 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_1589 ec76064_2162_1_1652) (Bool.or Bool.true Bool.false) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2729 K b R hK hb hb' hR hR' (ec76064_2162_1_2311 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2737 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec76064_2162_1_1261 K b R) ec76064_2162_1_802 → False :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) (a : @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec76064_2162_1_1261 K b R) ec76064_2162_1_802) ↦ @Mathlib.Tactic.Linarith.lt_irrefl.{0} Real Real.instPreorder ec76064_2162_1_152 (ec76064_2162_1_2439 K b R (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing (ec76064_2162_1_2731 K b R) (ec76064_2162_1_1691 K b R) ec76064_2162_1_434 (@Eq.mp.{0} (ec76064_2162_1_200 (ec76064_2162_1_2732 K b R) ec76064_2162_1_434) (ec76064_2162_1_200 (ec76064_2162_1_2731 K b R) ec76064_2162_1_434) (@ec76064_2162_1_11 (ec76064_2162_1_2732 K b R) (ec76064_2162_1_2731 K b R) ec76064_2162_1_630 (@ec76064_2162_1_42 (ec76064_2162_1_2736 K b R) (ec76064_2162_1_2734 K b R) ec76064_2162_1_652 (ec76064_2162_1_2731 K b R) (@Eq.trans.{1} Real (ec76064_2162_1_2736 K b R) (ec76064_2162_1_2734 K b R) (ec76064_2162_1_2734 K b R) (ec76064_2162_1_1390 (ec76064_2162_1_2735 K b R) ec76064_2162_1_1806) (ec76064_2162_1_1466 (ec76064_2162_1_2735 K b R) ec76064_2162_1_1830)) (@ec76064_2162_1_754 (ec76064_2162_1_2733 K b R) ec76064_2162_1_1180 (ec76064_2162_1_1677 K b R) ec76064_2162_1_1107 (@ec76064_2162_1_754 (ec76064_2162_1_491 R) (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1400 R) (ec76064_2162_1_1355 K b R) (@Mathlib.Tactic.CancelDenoms.add_subst.{0} Real ec76064_2162_1_132 ec76064_2162_1_652 R ec76064_2162_1_150 (ec76064_2162_1_881 R) ec76064_2162_1_943 (ec76064_2162_1_936 R) (@rfl.{1} Real (ec76064_2162_1_904 ec76064_2162_1_150))) (ec76064_2162_1_1377 K b R)) ec76064_2162_1_1947))) (@Mathlib.Tactic.Linarith.mul_neg.{0} Real Real.instRing Real.partialOrder Real.instIsStrictOrderedRing (ec76064_2162_1_2736 K b R) ec76064_2162_1_596 (@Mathlib.Tactic.Linarith.sub_neg_of_lt.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec76064_2162_1_2733 K b R) ec76064_2162_1_802 a) ec76064_2162_1_1431)) (ec76064_2162_1_2724 K b R hK hb hb' hR hR')))

omit [Fintype I] in
theorem ec76064_2162_1_2738 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec76064_2162_1_802 (ec76064_2162_1_1261 K b R) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ @le_of_not_gt.{0} Real Real.linearOrder ec76064_2162_1_802 (ec76064_2162_1_1261 K b R) (ec76064_2162_1_2737 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2739 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → ec76064_2162_1_103 ec76064_2162_1_802 (ec76064_2162_1_1261 K b R) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ @id.{0} (ec76064_2162_1_103 ec76064_2162_1_802 (ec76064_2162_1_1261 K b R)) (ec76064_2162_1_2738 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2740 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1255 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_2162_1_491 R)) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) (Nat.add ec76064_2162_1_1589 ec76064_2162_1_1652) (ec76064_2162_1_1255 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_2162_1_491 R)) (ec76064_2162_1_538 ec76064_2162_1_47) (Nat.mul (nat_lit 2) ec76064_2162_1_632) (ec76064_2162_1_1768 K b R ec76064_2162_1_47 (ec76064_2162_1_1255 K b R) ec76064_2162_1_350 (ec76064_2162_1_1994 K b R)) (ec76064_2162_1_1771 K b R (ec76064_2162_1_491 R) ec76064_2162_1_632 (nat_lit 2) (ec76064_2162_1_1767 K b R ec76064_2162_1_134 (ec76064_2162_1_491 R) (ec76064_2162_1_1345 K b R) (ec76064_2162_1_1989 K b R))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec76064_2162_1_2730 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2741 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec76064_2162_1_1255 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec76064_2162_1_491 R)) :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_145 (ec76064_2162_1_1255 K b R) (ec76064_2162_1_491 R) (ec76064_2162_1_2025 K b R hR) (ec76064_2162_1_2740 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_4235_1_561 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_4235_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_192 ec76064_4235_1_53) :=
  fun (B K : Real) ↦ ec76064_4235_1_486 B K ec76064_4235_1_53 ec76064_4235_1_177 ec76064_4235_1_167 (ec76064_4235_1_558 B K)

omit [Fintype I] in
theorem ec76064_4235_1_582 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_4235_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_4235_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_231 ec76064_4235_1_215) Bool.false :=
  fun (B K : Real) ↦ ec76064_4235_1_491 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_4235_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_4235_1_33) ec76064_4235_1_231 ec76064_4235_1_215 (ec76064_4235_1_492 B K ec76064_4235_1_177 ec76064_4235_1_222 (nat_lit 594) (ec76064_4235_1_561 B K)) (ec76064_4235_1_487 B K ec76064_4235_1_33 ec76064_4235_1_204 (nat_lit 256) (ec76064_4235_1_485 B K (nat_lit 1) ec76064_4235_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11528031004)) (ec76064_4235_1_565 B K)))

omit [Fintype I] in
theorem ec76064_4235_1_583 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_231 ec76064_4235_1_215) Bool.false :=
  fun (B K : Real) ↦ ec76064_4235_1_582 B K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit [Fintype I] in
theorem ec76064_4235_1_587 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.mul (Nat.succ (nat_lit 1048573)) ec76064_4235_1_336) Bool.false :=
  fun (B K : Real) ↦ ec76064_4235_1_488 B K ec76064_4235_1_336 Bool.false (nat_lit 1048573) (ec76064_4235_1_583 B K)

omit [Fintype I] in
theorem ec76064_4235_1_599 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_4235_1_162 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_148 B) ec76064_4235_1_92) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_267 ec76064_4235_1_348) Bool.true :=
  fun (B K : Real) ↦ ec76064_4235_1_489 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_4235_1_162 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_4235_1_148 B) ec76064_4235_1_92) ec76064_4235_1_267 ec76064_4235_1_348 (ec76064_4235_1_492 B K (ec76064_4235_1_162 B) ec76064_4235_1_255 (nat_lit 65536) (ec76064_4235_1_486 B K ec76064_4235_1_116 (ec76064_4235_1_162 B) (ec76064_4235_1_418 B) (ec76064_4235_1_544 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_4235_1_482 B K) (ec76064_4235_1_148 B) ec76064_4235_1_92 ec76064_4235_1_243 ec76064_4235_1_227 (ec76064_4235_1_485 B K ec76064_4235_1_105 (ec76064_4235_1_148 B) (ec76064_4235_1_376 B) (ec76064_4235_1_550 B K)) (ec76064_4235_1_487 B K ec76064_4235_1_68 ec76064_4235_1_211 (nat_lit 1048576) (ec76064_4235_1_564 B K)))

omit [Fintype I] in
theorem ec76064_4235_1_600 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_267 ec76064_4235_1_348) Bool.true :=
  fun (B K : Real) ↦ ec76064_4235_1_599 B K ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec76064_4235_1_148 B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules B ec76064_4235_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)

omit [Fintype I] in
theorem ec76064_4235_1_602 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.mul (Nat.succ (nat_lit 511)) ec76064_4235_1_412) Bool.true :=
  fun (B K : Real) ↦ ec76064_4235_1_488 B K ec76064_4235_1_412 Bool.true (nat_lit 511) (ec76064_4235_1_600 B K)

omit [Fintype I] in
theorem ec76064_4235_1_612 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_377 ec76064_4235_1_346) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K ec76064_4235_1_377 ec76064_4235_1_346 Bool.false Bool.false (ec76064_4235_1_488 B K ec76064_4235_1_369 Bool.false (nat_lit 268434943) (ec76064_4235_1_490 B K ec76064_4235_1_177 ec76064_4235_1_31 ec76064_4235_1_222 ec76064_4235_1_313 (ec76064_4235_1_561 B K) (ec76064_4235_1_485 B K ec76064_4235_1_174 ec76064_4235_1_31 (ec76064_4235_1_461 B K) (ec76064_4235_1_483 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec76064_4235_1_587 B K)

omit [Fintype I] in
theorem ec76064_4235_1_619 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_372 ec76064_4235_1_415) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ ec76064_4235_1_493 B K ec76064_4235_1_372 ec76064_4235_1_415 Bool.false Bool.true (ec76064_4235_1_488 B K ec76064_4235_1_365 Bool.false (nat_lit 511) (ec76064_4235_1_491 B K (ec76064_4235_1_171 B) (ec76064_4235_1_8 K) ec76064_4235_1_236 ec76064_4235_1_289 (ec76064_4235_1_486 B K ec76064_4235_1_79 (ec76064_4235_1_171 B) ec76064_4235_1_323 (ec76064_4235_1_554 B K)) (ec76064_4235_1_485 B K ec76064_4235_1_138 (ec76064_4235_1_8 K) (ec76064_4235_1_450 B) (ec76064_4235_1_532 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec76064_4235_1_152 B) K hBK (ec76064_4235_1_161 B)))) (ec76064_4235_1_602 B K)

omit [Fintype I] in
theorem ec76064_4235_1_621 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_425 ec76064_4235_1_429) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K ec76064_4235_1_425 ec76064_4235_1_429 Bool.false Bool.false (ec76064_4235_1_488 B K ec76064_4235_1_421 Bool.false (nat_lit 268434943) (ec76064_4235_1_490 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_4235_1_71 ec76064_4235_1_33) ec76064_4235_1_38 ec76064_4235_1_361 ec76064_4235_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_4235_1_482 B K) ec76064_4235_1_71 ec76064_4235_1_33 ec76064_4235_1_322 ec76064_4235_1_202 (ec76064_4235_1_492 B K ec76064_4235_1_31 ec76064_4235_1_316 (nat_lit 1) (ec76064_4235_1_486 B K ec76064_4235_1_174 ec76064_4235_1_31 (ec76064_4235_1_461 B K) (ec76064_4235_1_483 B K))) (ec76064_4235_1_486 B K (nat_lit 1) ec76064_4235_1_33 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11528031004)) (ec76064_4235_1_565 B K))) (ec76064_4235_1_485 B K ec76064_4235_1_159 ec76064_4235_1_38 (ec76064_4235_1_454 B K) (ec76064_4235_1_527 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))) (ec76064_4235_1_612 B K)

omit [Fintype I] in
theorem ec76064_4235_1_623 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) ec76064_4235_1_464 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_465 ec76064_4235_1_464) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K ec76064_4235_1_465 ec76064_4235_1_464 Bool.false Bool.true (ec76064_4235_1_621 B K)

omit [Fintype I] in
theorem ec76064_4235_1_629 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec70422_944_1_50 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_944_1_34

@[reducible] noncomputable def ec70422_944_1_95 :
    Nat :=
  Nat.add ec70422_944_1_50 ec70422_944_1_48

theorem ec70422_944_1_225 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x → Not (@LE.le.{0} Real Real.instLE (ec70422_944_1_91 x) (ec70422_944_1_12 x)) → False :=
  fun (x : Real) (hx : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x) (h : Not (@LE.le.{0} Real Real.instLE (ec70422_944_1_91 x) (ec70422_944_1_12 x))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4416032145408) ec70422_944_1_76 (ec70422_944_1_185 x) (Nat.add ec70422_944_1_203 ec70422_944_1_206) (ec70422_944_1_224 x hx (ec70422_944_1_197 x ec70422_944_1_186 ec70422_944_1_202 Bool.true Bool.true (ec70422_944_1_197 x ec70422_944_1_138 ec70422_944_1_162 Bool.false Bool.true (ec70422_944_1_195 x ec70422_944_1_133 Bool.false (nat_lit 65535) (ec70422_944_1_196 x x (ec70422_944_1_13 x) ec70422_944_1_101 ec70422_944_1_80 (ec70422_944_1_191 x ec70422_944_1_19 x (ec70422_944_1_99 x) (ec70422_944_1_216 x)) (ec70422_944_1_190 x (nat_lit 1) (ec70422_944_1_13 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4416032145408)) (ec70422_944_1_218 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false x).2)) (ec70422_944_1_199 x (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_944_1_13 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp x) ec70422_944_1_37) ec70422_944_1_92 ec70422_944_1_149 (ec70422_944_1_200 x (ec70422_944_1_13 x) ec70422_944_1_82 (nat_lit 65536) (ec70422_944_1_191 x (nat_lit 1) (ec70422_944_1_13 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4416032145408)) (ec70422_944_1_218 x))) (ec70422_944_1_198 x (Real.exp x) ec70422_944_1_37 ec70422_944_1_113 ec70422_944_1_100 (ec70422_944_1_215 x) (ec70422_944_1_220 x)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (Real.exp x)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false x).1)))) (ec70422_944_1_197 x ec70422_944_1_177 ec70422_944_1_155 Bool.true Bool.false (ec70422_944_1_195 x ec70422_944_1_165 Bool.true (nat_lit 65535) (ec70422_944_1_199 x (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec70422_944_1_1 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x ec70422_944_1_37) ec70422_944_1_125 ec70422_944_1_140 (ec70422_944_1_200 x (ec70422_944_1_1 x) ec70422_944_1_120 (nat_lit 65536) (ec70422_944_1_191 x ec70422_944_1_68 (ec70422_944_1_1 x) (ec70422_944_1_184 x) (ec70422_944_1_192 x))) (ec70422_944_1_198 x x ec70422_944_1_37 ec70422_944_1_103 ec70422_944_1_100 (ec70422_944_1_190 x ec70422_944_1_19 x (ec70422_944_1_99 x) (ec70422_944_1_216 x)) (ec70422_944_1_220 x)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false x).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero x (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_944_1_89 x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70422_944_1_15 ec70422_944_1_129 (Nat.add ec70422_944_1_64 ec70422_944_1_95) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_944_1_89 (nat_lit 0) (ec70422_944_1_24 ec70422_944_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70422_944_1_137) (ec70422_944_1_135 ec70422_944_1_10 ec70422_944_1_89 ec70422_944_1_63 ec70422_944_1_134) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70422_944_1_137 ec70422_944_1_64 ec70422_944_1_95 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70422_944_1_137 ec70422_944_1_40 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70422_944_1_137 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70422_944_1_23 (nat_lit 0) ec70422_944_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70422_944_1_137) (ec70422_944_1_139 (nat_lit 1) ec70422_944_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_944_1_188) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70422_944_1_137 ec70422_944_1_39 ec70422_944_1_89 ec70422_944_1_50 ec70422_944_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70422_944_1_137 ec70422_944_1_23 ec70422_944_1_34 (nat_lit 10) (ec70422_944_1_135 (nat_lit 1) ec70422_944_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70422_944_1_188)) (ec70422_944_1_139 ec70422_944_1_10 ec70422_944_1_89 ec70422_944_1_63 ec70422_944_1_134) ec70422_944_1_123))) hx))))) (ec70422_944_1_195 x ec70422_944_1_153 Bool.false (nat_lit 67108863) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70422_944_1_194 x) (ec70422_944_1_18 x) (ec70422_944_1_96 x) ec70422_944_1_108 ec70422_944_1_115 (ec70422_944_1_191 x ec70422_944_1_31 (ec70422_944_1_18 x) (ec70422_944_1_119 x) (ec70422_944_1_214 x)) (ec70422_944_1_190 x ec70422_944_1_58 (ec70422_944_1_96 x) (ec70422_944_1_156 x) (ec70422_944_1_208 x)) (ec70422_944_1_20 (nat_lit 0) (ec70422_944_1_7 x) (ec70422_944_1_86 x) (ec70422_944_1_5 x).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec70422_944_1_51 (ec70422_944_1_163 x) (Nat.add ec70422_944_1_114 ec70422_944_1_159) (ec70422_944_1_7 x) (ec70422_944_1_86 x) (ec70422_944_1_54 ec70422_944_1_4) (ec70422_944_1_53 ec70422_944_1_29) (ec70422_944_1_181 x ec70422_944_1_4 (ec70422_944_1_7 x) (ec70422_944_1_56 x) (ec70422_944_1_209 x)) (ec70422_944_1_182 x ec70422_944_1_29 (ec70422_944_1_86 x) (ec70422_944_1_147 x) (ec70422_944_1_180 x)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70422_944_1_183 x ec70422_944_1_114 ec70422_944_1_159 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70422_944_1_179 x) (ec70422_944_1_7 x) (ec70422_944_1_22 x) ec70422_944_1_67 ec70422_944_1_62 (ec70422_944_1_182 x ec70422_944_1_4 (ec70422_944_1_7 x) (ec70422_944_1_56 x) (ec70422_944_1_209 x)) (ec70422_944_1_181 x (nat_lit 1) (ec70422_944_1_22 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_944_1_212 x)) (ec70422_944_1_11 x).2) (ec70422_944_1_183 x ec70422_944_1_127 ec70422_944_1_118 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70422_944_1_179 x) (ec70422_944_1_106 x) (ec70422_944_1_86 x) ec70422_944_1_74 ec70422_944_1_81 (ec70422_944_1_182 x ec70422_944_1_17 (ec70422_944_1_106 x) (ec70422_944_1_93 x) (ec70422_944_1_205 x)) (ec70422_944_1_181 x ec70422_944_1_29 (ec70422_944_1_86 x) (ec70422_944_1_147 x) (ec70422_944_1_180 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec70422_944_1_86 x)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70422_944_1_179 x) (ec70422_944_1_22 x) (ec70422_944_1_106 x) ec70422_944_1_59 ec70422_944_1_71 (ec70422_944_1_182 x (nat_lit 1) (ec70422_944_1_22 x) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70422_944_1_212 x)) (ec70422_944_1_181 x ec70422_944_1_17 (ec70422_944_1_106 x) (ec70422_944_1_93 x) (ec70422_944_1_205 x)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec70422_944_1_12 x) (ec70422_944_1_91 x) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70422_944_1_91 x) (ec70422_944_1_12 x) h) (ec70422_944_1_11 x).1))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec70422_944_1_226 :
    ∀ (x : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x → @LE.le.{0} Real Real.instLE (ec70422_944_1_91 x) (ec70422_944_1_12 x) :=
  fun (x : Real) (hx : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) x) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec70422_944_1_91 x) (ec70422_944_1_12 x)) (ec70422_944_1_225 x hx)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma tower_room {x : ℝ} (hx : 10 ≤ x) : exp (x ^ 64) ≤ exp^[3] x := by
  exact ((by (try delta Nat.iterate); exact (ec70422_944_1_226 x hx)))

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_96 :
    Nat :=
  ec70422_1298_1_85 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_106 :
    Nat :=
  ec70422_1298_1_91 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_161 :
    Nat :=
  ec70422_1298_1_132 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1298_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70422_1298_1_110), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 s ec70422_1298_1_110 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec70422_1298_1_110

omit [Fintype I] in
theorem ec70422_1298_1_165 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1298_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8788) ec70422_1298_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_167 :
    Nat :=
  ec70422_1298_1_127 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1298_1_168 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1298_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec70422_1298_1_108

omit [Fintype I] in
theorem ec70422_1298_1_172 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1298_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8788) ec70422_1298_1_95

omit [Fintype I] in
theorem ec70422_1298_1_175 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1298_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec70422_1298_1_108

omit [Fintype I] in
theorem ec70422_1298_1_176 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1298_1_95) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8788) ec70422_1298_1_95 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8788) ec70422_1298_1_95

omit [Fintype I] in
theorem ec70422_1298_1_179 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70422_1298_1_110) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec70422_1298_1_110

omit [Fintype I] in
theorem ec70422_1298_1_180 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1298_1_108) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec70422_1298_1_108 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec70422_1298_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_181 :
    Nat :=
  ec70422_1298_1_133 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1298_1_182 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70422_1298_1_110) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec70422_1298_1_110 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec70422_1298_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_184 :
    Nat :=
  ec70422_1298_1_85 ec70422_1298_1_24

omit [Fintype I] in
theorem ec70422_1298_1_188 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70422_1298_1_110) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec70422_1298_1_110

omit [Fintype I] in
theorem ec70422_1298_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1298_1_108) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70422_1298_1_108 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec70422_1298_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_202 :
    Nat :=
  ec70422_1298_1_130 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_209 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_96

omit [Fintype I] in
theorem ec70422_1298_1_211 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70422_1298_1_110) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70422_1298_1_110 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70422_1298_1_110 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70422_1298_1_110 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec70422_1298_1_110

omit [Fintype I] in
theorem ec70422_1298_1_213 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1298_1_95), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 s ec70422_1298_1_95 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8788) ec70422_1298_1_95

omit [Fintype I] in
theorem ec70422_1298_1_214 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec70422_1298_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec70422_1298_1_95 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_1298_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8788) ec70422_1298_1_95

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_218 :
    Nat :=
  ec70422_1298_1_124 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_219 :
    Nat :=
  Nat.mul (nat_lit 10) ec70422_1298_1_106

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_220 :
    Nat :=
  ec70422_1298_1_151 (nat_lit 1)

omit [Fintype I] in
theorem ec70422_1298_1_222 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70422_1298_1_108), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70422_1298_1_108 s ec70422_1298_1_108 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec70422_1298_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_233 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1298_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_237 :
    Nat :=
  ec70422_1298_1_132 ec70422_1298_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_243 :
    Nat :=
  ec70422_1298_1_130 ec70422_1298_1_7

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_254 :
    Nat :=
  Nat.mul (nat_lit 1173) ec70422_1298_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_261 :
    Nat :=
  ec70422_1298_1_133 ec70422_1298_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_264 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_267 :
    Nat :=
  ec70422_1298_1_127 ec70422_1298_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_273 :
    Nat :=
  ec70422_1298_1_151 ec70422_1298_1_7

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_287 :
    Nat :=
  ec70422_1298_1_124 ec70422_1298_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_300 :
    Nat → Nat :=
  Nat.add ec70422_1298_1_233

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_301 :
    Nat :=
  ec70422_1298_1_13 ec70422_1298_1_209

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_309 :
    Nat :=
  ec70422_1298_1_124 ec70422_1298_1_64

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_314 :
    Nat :=
  ec70422_1298_1_132 ec70422_1298_1_64

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_315 :
    Nat :=
  ec70422_1298_1_133 ec70422_1298_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_319 :
    Nat :=
  ec70422_1298_1_127 ec70422_1298_1_41

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_322 :
    Nat :=
  ec70422_1298_1_130 ec70422_1298_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_327 :
    Nat :=
  ec70422_1298_1_151 ec70422_1298_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_330 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1298_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_343 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_267

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_348 :
    Nat → Nat :=
  Nat.add ec70422_1298_1_327

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_360 :
    Nat :=
  Nat.mul (nat_lit 512) ec70422_1298_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_362 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_1298_1_319

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_377 :
    Nat → Nat :=
  Nat.add ec70422_1298_1_362

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_396 :
    Nat :=
  Nat.add ec70422_1298_1_219 ec70422_1298_1_184

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_428 :
    Nat :=
  Nat.add ec70422_1298_1_202 ec70422_1298_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_432 :
    Nat :=
  ec70422_1298_1_348 ec70422_1298_1_202

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_435 :
    Nat :=
  Nat.add ec70422_1298_1_181 ec70422_1298_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_438 :
    Nat :=
  ec70422_1298_1_300 ec70422_1298_1_330

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_439 :
    Nat :=
  Nat.add ec70422_1298_1_261 ec70422_1298_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_442 :
    Nat :=
  Nat.add ec70422_1298_1_243 ec70422_1298_1_322

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_443 :
    Nat :=
  Nat.add ec70422_1298_1_309 ec70422_1298_1_237

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_449 :
    Nat :=
  Nat.add ec70422_1298_1_287 ec70422_1298_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_451 :
    Nat :=
  ec70422_1298_1_348 ec70422_1298_1_243

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_457 :
    Nat :=
  ec70422_1298_1_300 ec70422_1298_1_360

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_472 :
    Nat :=
  ec70422_1298_1_16 ec70422_1298_1_443

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_474 :
    Nat :=
  ec70422_1298_1_16 ec70422_1298_1_449

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_512 :
    Nat :=
  Nat.add ec70422_1298_1_439 ec70422_1298_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_518 :
    Nat :=
  Nat.add ec70422_1298_1_220 ec70422_1298_1_442

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_519 :
    Nat :=
  Nat.add ec70422_1298_1_435 ec70422_1298_1_267

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_520 :
    Nat :=
  Nat.add ec70422_1298_1_273 ec70422_1298_1_428

omit [Fintype I] in
theorem ec70422_1298_1_569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517 ec70422_1298_1_61 ec70422_1298_1_517 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_635 :
    Nat :=
  ec70422_1298_1_377 ec70422_1298_1_512

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_637 :
    Nat :=
  ec70422_1298_1_377 ec70422_1298_1_519

omit [Fintype I] in
theorem ec70422_1298_1_684 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) d t :=
  fun (n : Real) ↦ ec70422_1298_1_165 (ec70422_1298_1_616 n)

omit [Fintype I] in
theorem ec70422_1298_1_687 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) ec70422_1298_1_95 (ec70422_1298_1_616 n) :=
  fun (n : Real) ↦ ec70422_1298_1_213 (ec70422_1298_1_616 n)

omit [Fintype I] in
theorem ec70422_1298_1_710 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 ec70422_1298_1_619 ec70422_1298_1_95 ec70422_1298_1_619 :=
  ec70422_1298_1_213 ec70422_1298_1_619

omit [Fintype I] in
theorem ec70422_1298_1_891 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517 ec70422_1298_1_24 ec70422_1298_1_275 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70422_1298_1_61 ec70422_1298_1_517 ec70422_1298_1_24 ec70422_1298_1_390 ec70422_1298_1_275 ec70422_1298_1_569

omit [Fintype I] in
theorem ec70422_1298_1_933 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) ec70422_1298_1_64 ec70422_1298_1_531 :=
  fun (n : Real) ↦ ec70422_1298_1_684 n ec70422_1298_1_64 (ec70422_1298_1_4 n) ec70422_1298_1_531 (ec70422_1298_1_687 n)

omit [Fintype I] in
theorem ec70422_1298_1_977 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec70422_1298_1_95 (ec70422_1298_1_616 n) ec70422_1298_1_28 ec70422_1298_1_269 :=
  fun (n : Real) ↦ ec70422_1298_1_684 n ec70422_1298_1_28 ec70422_1298_1_411 ec70422_1298_1_269 (ec70422_1298_1_933 n)

omit [Fintype I] in
theorem ec70422_1919_1_17 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.tower_room n hn

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealIdentity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial identity in the derivative ideal

`identity` gives the elimination step in the gluing argument. Compared with
the manuscript's elimination lemma, it allows smaller derivative weight and
looser degree bounds, with an explicit lower bound on the characteristic.

We apply the high-index projection method from `OAI.NumberTheory.ABC.Zero`
at full Witt length. `DerivativeIdealFiltration` tracks membership of
Frobenius powers of derivatives in a fixed ideal, including degree bounds
for the multipliers. In the product rule one factor in each summand supplies
membership. The other can be absorbed into the multipliers.

`DerivativeIdealDescent` uses Wronskians to annihilate the tangent derivatives
at level `k > 0`. Raising to a bounded power, differentiating and taking
a Frobenius root lowers the level from `k` to `k - 1` and the index bound
from `p ^ k` to `p ^ (k - 1)`. At level zero the degree bound forces the
resulting polynomial to depend only on base slots. Its certified ideal
membership yields the required polynomial identity.

We start with a fourth power and bound the degree cost of descent by a
triple exponential in the initial parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (jump rise)
open Real (exp)

/-! ## Degree bounds for the descent

We control (quantity + 1) by *double* exponentials, absorbing squarings
by increments in the argument.
-/

/-! ## The identity -/

/-- Suppose `a ≥ 10` and `p` is a prime larger than the triple exponential
of `a`. Let `K` be a perfect field of characteristic `p`, and `f` a nonzero
scalar polynomial over `K` on a finite tuple of length-`s` Witt vectors
(`s ≥ 1`). Assume the tuple size and Witt length are at most `a`, and `f`
has weighted degree at most `a * P` with `P = p ^ (s - 1)`.

Then there's a nonzero ordinary polynomial `g` such that `g` in the `P`-th
powers of the base slots lies in the ideal of invariant derivatives of
`f` through weight `P / 4`. Moreover `g` has degree bounded by the triple
exponential, and the ideal membership has multipliers of weighted degree
at most that bound times `P`. -/
theorem identity (a : ℝ) (ha : 10 ≤ a)
    (σ : Type*) [Fintype σ] (hσ : Fintype.card σ ≤ a)
    (s : ℕ) [NeZero s] (hs : s ≤ a)
    (p : ℕ) [Fact p.Prime] (hp : exp^[3] a < p)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (hf : f ≠ 0) (hd : Deg (wt p) (a * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ exp^[3] a ∧
      ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → WP σ s K),
        (∀ i ∈ I, Finsupp.weight (wt p) i ≤ (p : ℝ) ^ (s - 1) / 4 ∧
          Deg (wt p) (exp^[3] a * (p : ℝ) ^ (s - 1)) (R i)) ∧
        aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g = ∑ i ∈ I, R i * invDeriv p i f := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  let k := s - 1
  let A := ⌈4 * a⌉₊
  have hk : k < s := Nat.sub_lt (NeZero.pos s) (by decide)
  have hr := bound_rise ha hσ ((Nat.cast_le (α := ℝ)).mpr hk.le |>.trans hs)
  have hrp := (Nat.cast_lt (α := ℝ)).mp (hr.trans_lt hp)
  -- Raise to the fourth power for index p ^ k, then descend.
  have hstart : DerivativeCertificate p f 0 (A * (p : ℝ) ^ k) ((p : ℝ) ^ k) (f ^ 4) := by
    refine ((DerivativeCertificate.initial (by positivity) hd).pow 4).mono ?_ ?_
    · rw [← mul_assoc, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _
    · rw [Nat.cast_ofNat]
      exact le_of_eq (by dsimp only [k] <;> ring)
  obtain ⟨g, hg, hdeg, R, hR, heq⟩ :=
    project k A hk (Nat.zero_add _) hrp (pow_ne_zero _ hf) hstart
  refine ⟨g, hg, le_trans (by exact_mod_cast hdeg) hr, derivativeIndices p f, R, ?_, heq⟩
  intro i hi
  refine ⟨(Finset.mem_filter.mp hi).2, (hR i).mono ?_⟩
  rw [mul_comm]
  gcongr

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec48127_5092_1_424 :
    Nat :=
  ec48127_5092_1_9 ec48127_5092_1_407

omit g in
@[reducible] noncomputable def ec48127_5092_1_425 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec48127_5092_1_410

omit g in
@[reducible] noncomputable def ec48127_5092_1_432 :
    Nat :=
  Nat.add ec48127_5092_1_304 ec48127_5092_1_343

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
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

@[reducible] noncomputable def ec74239_1292_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_85

@[reducible] noncomputable def ec74239_1292_1_92 :
    Nat :=
  ec74239_1292_1_87 (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


