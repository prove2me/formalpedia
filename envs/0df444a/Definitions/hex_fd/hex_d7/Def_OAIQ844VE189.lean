-- Prove2me | Definitions.hex_fd.hex_d7.Def_OAIQ844VE189
-- name    : OAIQ844VE189
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:12:30.607486+00:00
-- url     : https://prove2.me/theorems/fdd786ab-8ac1-597b-860f-560ce84061fb
-- title:
--   Definitions bundle OAIQ844VE189 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 438 declarations of OpenAI's Lean: 286 definitions and 152 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_259`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_261`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_275`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_292`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_294`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_295`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_296`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_297`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_302`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_303`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_306`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_316`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_318`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_322`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_332`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_339`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_341`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_344`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_347`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_348`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_349`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_350`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_354` and 246 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE169`, `OAIQ844VE170`, `OAIQ844VE171`, `OAIQ844VE172`, `OAIQ844VE173` and `OAIQ844VE175` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE206`, `OAIQ844VE207`, `OAIQ844VE208` and `OAIQ844VE212`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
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
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_54.hex_47.Def_OAIQ844VE169
import Definitions.hex_4f.hex_ed.Def_OAIQ844VE170
import Definitions.hex_8d.hex_c9.Def_OAIQ844VE171
import Definitions.hex_46.hex_e2.Def_OAIQ844VE172
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_64.hex_e6.Def_OAIQ844VE175

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec76064_2162_1_2502 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1217 ec76064_2162_1_1373) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2463 K b R M (ec76064_2162_1_2008 K M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2511 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_2162_1_1597) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1597 Bool.false (nat_lit 131071) (ec76064_2162_1_2502 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2523 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1065 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1609 ec76064_2162_1_1065) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1609 ec76064_2162_1_1065 Bool.false Bool.true (ec76064_2162_1_2511 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2627 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1609 ec76064_2162_1_1065) (Bool.or Bool.false Bool.true) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2523 K b R M hK hM hM' (ec76064_2162_1_2536 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2629 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1800 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1683 ec76064_2162_1_1800) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1683 ec76064_2162_1_1800 Bool.true Bool.false (ec76064_2162_1_2627 K b R M hK hM hM')

omit [Fintype I] in
theorem ec76064_2162_1_2742 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.add ec76064_2162_1_484 ec76064_2162_1_815) Bool.false :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1576 K b R (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) ec76064_2162_1_484 ec76064_2162_1_815 (ec76064_2162_1_1574 K b R ec76064_2162_1_4 (ec76064_2162_1_1276 K b R) ec76064_2162_1_413 (ec76064_2162_1_1874 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1573 K b R) (ec76064_2162_1_540 R) ec76064_2162_1_669 ec76064_2162_1_573 ec76064_2162_1_568 (ec76064_2162_1_1571 K b R ec76064_2162_1_167 (ec76064_2162_1_540 R) (ec76064_2162_1_1452 K b R) (ec76064_2162_1_1572 K b R)) (ec76064_2162_1_1583 K b R ec76064_2162_1_634 ec76064_2162_1_517 (nat_lit 1) (ec76064_2162_1_1571 K b R ec76064_2162_1_117 ec76064_2162_1_634 (ec76064_2162_1_1358 K b R) (ec76064_2162_1_1820 K b R)))) (ec76064_2162_1_2741 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2743 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.mul (Nat.succ (nat_lit 15)) ec76064_2162_1_1024) Bool.false :=
  fun (K b R : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1575 K b R ec76064_2162_1_1024 Bool.false (nat_lit 15) (ec76064_2162_1_2742 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2744 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1057 ec76064_2162_1_1067) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2614 K b R M (ec76064_2162_1_2719 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2745 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 1)) ec76064_2162_1_1421) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1421 Bool.false (nat_lit 1) (ec76064_2162_1_2744 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2746 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1433 ec76064_2162_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1433 ec76064_2162_1_1740 Bool.false Bool.false (ec76064_2162_1_2745 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2747 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1244 ec76064_2162_1_1384) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2570 K b R M (ec76064_2162_1_2741 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2748 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1617) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1617 Bool.false (nat_lit 255) (ec76064_2162_1_2747 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2749 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1252 ec76064_2162_1_1369) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2574 K b R M (ec76064_2162_1_2741 K b R hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2750 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1757 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1625 ec76064_2162_1_1757) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1625 ec76064_2162_1_1757 Bool.false Bool.false (ec76064_2162_1_2748 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2751 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1606) Bool.false :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1606 Bool.false (nat_lit 127) (ec76064_2162_1_2749 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2752 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1759 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1615 ec76064_2162_1_1759) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1615 ec76064_2162_1_1759 Bool.false Bool.false (ec76064_2162_1_2751 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2753 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1433 ec76064_2162_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) ↦ ec76064_2162_1_2746 K b R M hK hb hb' hR hR' (ec76064_2162_1_2684 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2754 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1683 ec76064_2162_1_1800) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_2629 K b R M hK hM hM' (ec76064_2162_1_2753 K b R M hK hb hb' hR hR')

omit [Fintype I] in
theorem ec76064_2162_1_2755 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b → @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE R K → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LE.le.{0} Real Real.instLE M K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1937 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1848 ec76064_2162_1_1937) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hb : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b) (hb' : @LE.le.{0} Real Real.instLE b (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hR' : @LE.le.{0} Real Real.instLE R K) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (hM' : @LE.le.{0} Real Real.instLE M K) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1848 ec76064_2162_1_1937 Bool.true Bool.false (ec76064_2162_1_2754 K b R M hK hb hb' hR hR' hM hM')

omit [Fintype I] in
theorem ec76064_3062_1_1033 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_3062_1_701 m K) (ec76064_3062_1_474 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_701 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_3062_1_474 K))) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_3062_1_701 m K) (ec76064_3062_1_474 K)).2.2.2.2.2.2.2.2.2.2.1 (ec76064_3062_1_1031 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1175 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_815 ec76064_3062_1_717) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1135 m K (ec76064_3062_1_980 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1188 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_872) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_961 m K ec76064_3062_1_872 Bool.false (nat_lit 63) (ec76064_3062_1_1175 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1233 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_558 ec76064_3062_1_824) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1227 m K (ec76064_3062_1_977 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1236 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_853) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_961 m K ec76064_3062_1_853 Bool.false (nat_lit 63) (ec76064_3062_1_1233 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1242 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_889 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_857 ec76064_3062_1_889) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_857 ec76064_3062_1_889 Bool.false Bool.true (ec76064_3062_1_1236 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1248 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_601 ec76064_3062_1_565) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1243 m K (ec76064_3062_1_972 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1249 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_3062_1_761) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_961 m K ec76064_3062_1_761 Bool.false (nat_lit 255) (ec76064_3062_1_1247 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1253 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_760) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_961 m K ec76064_3062_1_760 Bool.false (nat_lit 63) (ec76064_3062_1_1248 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1254 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_807 ec76064_3062_1_674) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1235 m K (ec76064_3062_1_982 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1259 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_854) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_961 m K ec76064_3062_1_854 Bool.false (nat_lit 63) (ec76064_3062_1_1254 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1260 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_873 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_768 ec76064_3062_1_873) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_768 ec76064_3062_1_873 Bool.false Bool.false (ec76064_3062_1_1253 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1263 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_770 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_856 ec76064_3062_1_770) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_856 ec76064_3062_1_770 Bool.false Bool.true (ec76064_3062_1_1259 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1280 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_797 ec76064_3062_1_658) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1264 m K (ec76064_3062_1_1033 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1281 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_849) Bool.false :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_961 m K ec76064_3062_1_849 Bool.false (nat_lit 63) (ec76064_3062_1_1280 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1282 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_851 ec76064_3062_1_555) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_851 ec76064_3062_1_555 Bool.false Bool.true (ec76064_3062_1_1281 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1287 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_768 ec76064_3062_1_873) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1260 m K hK hm (ec76064_3062_1_1188 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1289 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_906 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_895 ec76064_3062_1_906) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_895 ec76064_3062_1_906 Bool.false Bool.true (ec76064_3062_1_1287 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1294 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_772 ec76064_3062_1_769) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_1258 m K (ec76064_3062_1_1249 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1295 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_851 ec76064_3062_1_555) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1282 m K hK hm (ec76064_3062_1_1204 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1296 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_879 ec76064_3062_1_885) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_879 ec76064_3062_1_885 Bool.true Bool.false (ec76064_3062_1_1295 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1301 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_850 ec76064_3062_1_870) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_1271 m K (ec76064_3062_1_1294 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1303 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_882 ec76064_3062_1_901) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_1285 m K (ec76064_3062_1_1301 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1304 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_944 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_918 ec76064_3062_1_944) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) ↦ ec76064_3062_1_955 m K ec76064_3062_1_918 ec76064_3062_1_944 Bool.false Bool.true (ec76064_3062_1_1303 m K hK)

omit [Fintype I] in
theorem ec76064_3062_1_1305 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_879 ec76064_3062_1_885) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1296 m K hK hm (ec76064_3062_1_1298 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1306 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_905 ec76064_3062_1_934) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_905 ec76064_3062_1_934 Bool.true Bool.false (ec76064_3062_1_1305 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1308 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_905 ec76064_3062_1_934) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_1306 m K hK hm (ec76064_3062_1_1299 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1309 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_973 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_969 ec76064_3062_1_973) (Bool.or Bool.true Bool.true) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ ec76064_3062_1_955 m K ec76064_3062_1_969 ec76064_3062_1_973 Bool.true Bool.true (ec76064_3062_1_1308 m K hK hm)

omit [Fintype I] in
theorem ec76064_3062_1_1324 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → Not (ec76064_3062_1_53 ec76064_3062_1_123 (ec76064_3062_1_778 m K)) → False :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) (h : Not (ec76064_3062_1_53 ec76064_3062_1_123 (ec76064_3062_1_778 m K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) (Nat.add ec76064_3062_1_969 ec76064_3062_1_973) (ec76064_3062_1_1309 m K hK hm (ec76064_3062_1_1304 m K hK (ec76064_3062_1_1289 m K hK hm (ec76064_3062_1_1242 m K hK hm (ec76064_3062_1_1263 m K hK hm (ec76064_3062_1_961 m K ec76064_3062_1_762 Bool.true (nat_lit 63) (ec76064_3062_1_1240 m K (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec76064_3062_1_1323 m K) ec76064_3062_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec76064_3062_1_123 (ec76064_3062_1_1323 m K) h) (ec76064_3062_1_1031 m K hK hm))))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_1325 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → ec76064_3062_1_53 ec76064_3062_1_123 (ec76064_3062_1_778 m K) :=
  fun (m : Nat) (K : Real) (hK : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) K) (hm : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m)) ↦ @Classical.byContradiction (ec76064_3062_1_53 ec76064_3062_1_123 (ec76064_3062_1_778 m K)) (ec76064_3062_1_1324 m K hK hm)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma concentrate {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hK : 10 ≤ K)
    (hb : b ≤ K ^ 4)
    (hgap : (a + c) * (1 / K ^ 8) * (bound I + 1) ≤ c - a)
    (hm : exp (K ^ 20) ≤ m) (hp : 0 < p) :
    Concentrated I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) b (1 / K ^ 8) a c := by
  exact (by rename_i ec_h0; exact (ec76064_3062_1_1322 I ec_h0 m p K a b c ha hc hK hb hgap hm hp (ec76064_3062_1_1325 m K hK hm)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_151 :
    Nat :=
  Nat.add ec76064_4235_1_107 ec76064_4235_1_97

omit [Fintype I] in
theorem ec76064_4235_1_529 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_4235_1_149 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec76064_4235_1_60 ec76064_4235_1_257 (Nat.add ec76064_4235_1_119 ec76064_4235_1_151) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_4235_1_149 (nat_lit 0) (ec76064_4235_1_70 ec76064_4235_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_4235_1_298) (ec76064_4235_1_300 ec76064_4235_1_23 ec76064_4235_1_149 ec76064_4235_1_114 ec76064_4235_1_296) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_4235_1_298 ec76064_4235_1_119 ec76064_4235_1_151 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_4235_1_298 ec76064_4235_1_103 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_4235_1_298 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_4235_1_68 (nat_lit 0) ec76064_4235_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_4235_1_298) (ec76064_4235_1_299 (nat_lit 1) ec76064_4235_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_4235_1_423) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_4235_1_298 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_4235_1_68) ec76064_4235_1_149 ec76064_4235_1_107 ec76064_4235_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_4235_1_298 ec76064_4235_1_68 ec76064_4235_1_85 (nat_lit 10) (ec76064_4235_1_300 (nat_lit 1) ec76064_4235_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_4235_1_423)) (ec76064_4235_1_299 ec76064_4235_1_23 ec76064_4235_1_149 ec76064_4235_1_114 ec76064_4235_1_296) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_4235_1_149 ec76064_4235_1_68 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_4235_1_625 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_381 ec76064_4235_1_443) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ ec76064_4235_1_493 B K ec76064_4235_1_381 ec76064_4235_1_443 Bool.false Bool.true (ec76064_4235_1_488 B K ec76064_4235_1_375 Bool.false (nat_lit 268434943) (ec76064_4235_1_491 B K ec76064_4235_1_172 (ec76064_4235_1_19 B) ec76064_4235_1_280 ec76064_4235_1_270 (ec76064_4235_1_486 B K ec76064_4235_1_134 ec76064_4235_1_172 (ec76064_4235_1_432 B) (ec76064_4235_1_537 B K)) (ec76064_4235_1_545 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec76064_4235_1_149 B hB ec76064_4235_1_529))) (ec76064_4235_1_619 B K hBK)

omit [Fintype I] in
theorem ec76064_4235_1_628 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_465 ec76064_4235_1_464) (Bool.or Bool.false Bool.true) :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ ec76064_4235_1_623 B K (ec76064_4235_1_625 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_630 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → Not (ec76064_4235_1_25 B K) → False :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (h : Not (ec76064_4235_1_25 B K)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) (Nat.add ec76064_4235_1_522 ec76064_4235_1_524) (ec76064_4235_1_629 B K ec76064_4235_1_522 ec76064_4235_1_524 Bool.true Bool.true (ec76064_4235_1_629 B K ec76064_4235_1_442 ec76064_4235_1_457 Bool.true Bool.false (ec76064_4235_1_629 B K ec76064_4235_1_384 ec76064_4235_1_409 Bool.true Bool.true (ec76064_4235_1_488 B K ec76064_4235_1_380 Bool.true (nat_lit 511) (ec76064_4235_1_489 B K (ec76064_4235_1_8 K) (ec76064_4235_1_19 B) ec76064_4235_1_292 ec76064_4235_1_270 (ec76064_4235_1_486 B K ec76064_4235_1_138 (ec76064_4235_1_8 K) (ec76064_4235_1_450 B) (ec76064_4235_1_532 B K)) (ec76064_4235_1_545 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false K B (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe B K h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_4235_1_152 B) K (ec76064_4235_1_161 B) hBK)))) (ec76064_4235_1_610 B K)) (ec76064_4235_1_620 B K)) (ec76064_4235_1_628 B K hB hBK)) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_4235_1_631 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → ec76064_4235_1_25 B K :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ @Classical.byContradiction (ec76064_4235_1_25 B K) (ec76064_4235_1_630 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_632 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) B → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true K) :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true B K (ec76064_4235_1_631 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_633 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec76064_4235_1_149 K :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ @ec76064_4235_1_1 ec76064_4235_1_149 B K hB (ec76064_4235_1_631 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_646 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real Real.instLE (ec76064_4235_1_332 L H K) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68) (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K))) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec76064_4235_1_332 L H K) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.concentrate I ec_h0 m p K (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K)) (ec76064_4235_1_332 L H K) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68) (@ec76064_4235_1_45 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K) ec76064_4235_1_24 ec76064_4235_1_59 (ec76064_4235_1_136 L) (@ec76064_4235_1_113 (ec76064_4235_1_405 L H K) (Real.exp_pos (ec76064_4235_1_404 L H K)))) (@lt_add_of_nonneg_of_lt.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) ec76064_4235_1_24 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec76064_4235_1_43 L) ec76064_4235_1_66 ec76064_4235_1_68 (ec76064_4235_1_136 L) ec76064_4235_1_307) (ec76064_4235_1_633 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_650 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_4235_1_149 K ec76064_4235_1_529 (ec76064_4235_1_633 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_651 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv K) :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ (ec76064_4235_1_9 K).2.1 (ec76064_4235_1_650 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_652 :
    ∀ (B K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec76064_4235_1_61) :=
  fun (B K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ (ec76064_4235_1_118 K).1 (ec76064_4235_1_650 B K hB hBK)

omit [Fintype I] in
theorem ec76064_4235_1_682 :
    ∀ (L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K)) → False :=
  fun (L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (hH : @LE.le.{0} Real Real.instLE H B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) (h : Not (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 60) ec76064_4235_1_186 (ec76064_4235_1_508 L B H K) (Nat.add ec76064_4235_1_510 ec76064_4235_1_523) (ec76064_4235_1_675 L B H K ec76064_4235_1_510 ec76064_4235_1_523 Bool.false Bool.true (ec76064_4235_1_675 L B H K ec76064_4235_1_441 ec76064_4235_1_452 Bool.false Bool.false (ec76064_4235_1_675 L B H K ec76064_4235_1_397 ec76064_4235_1_389 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_4235_1_674 L B H K) ec76064_4235_1_391 Bool.false (nat_lit 1) (ec76064_4235_1_672 L B H K (ec76064_4235_1_3 B) (ec76064_4235_1_11 K) ec76064_4235_1_295 ec76064_4235_1_304 (ec76064_4235_1_670 L B H K ec76064_4235_1_139 (ec76064_4235_1_3 B) (ec76064_4235_1_460 L H K) (ec76064_4235_1_536 L B H K)) (ec76064_4235_1_677 L B H K) (ec76064_4235_1_632 B K hB hBK (ec76064_4235_1_83 L B (ec76064_4235_1_681 L H K hh h) hL)))) (ec76064_4235_1_516 L B H K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec76064_4235_1_11 K)) (ec76064_4235_1_166 K) ec76064_4235_1_315 ec76064_4235_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_4235_1_674 L B H K) (ec76064_4235_1_11 K) ec76064_4235_1_305 (nat_lit 4) (ec76064_4235_1_670 L B H K ec76064_4235_1_160 (ec76064_4235_1_11 K) (ec76064_4235_1_467 L B H K) (ec76064_4235_1_530 L B H K))) (ec76064_4235_1_671 L B H K ec76064_4235_1_133 (ec76064_4235_1_166 K) (ec76064_4235_1_668 L H K) (ec76064_4235_1_676 L B H K)) (ec76064_4235_1_118 K).2.1)) (ec76064_4235_1_627 L B H K)) (ec76064_4235_1_675 L B H K ec76064_4235_1_469 ec76064_4235_1_456 Bool.false Bool.true (ec76064_4235_1_675 L B H K ec76064_4235_1_385 ec76064_4235_1_448 Bool.false Bool.false (ec76064_4235_1_517 L B H K (ec76064_4235_1_165 K) (ec76064_4235_1_54 K) ec76064_4235_1_272 ec76064_4235_1_309 (ec76064_4235_1_670 L B H K ec76064_4235_1_125 (ec76064_4235_1_165 K) (ec76064_4235_1_440 L H K) (ec76064_4235_1_549 L B H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_4235_1_674 L B H K) (ec76064_4235_1_11 K) ec76064_4235_1_304 (nat_lit 2) (ec76064_4235_1_677 L B H K)) (ec76064_4235_1_122 K)) (ec76064_4235_1_675 L B H K ec76064_4235_1_411 ec76064_4235_1_395 Bool.false Bool.false (ec76064_4235_1_604 L B H K ((ec76064_4235_1_667 L H K).2.2.2.2.1 (ec76064_4235_1_679 L H K h))) (ec76064_4235_1_614 L B H K ((ec76064_4235_1_665 L H).2.2.2.2.1 (ec76064_4235_1_680 L H K hh h))))) (ec76064_4235_1_675 L B H K ec76064_4235_1_359 ec76064_4235_1_434 Bool.false Bool.true (ec76064_4235_1_672 L B H K (ec76064_4235_1_69 L) (ec76064_4235_1_3 B) ec76064_4235_1_228 ec76064_4235_1_290 (ec76064_4235_1_670 L B H K ec76064_4235_1_51 (ec76064_4235_1_69 L) (ec76064_4235_1_345 L H K) (ec76064_4235_1_568 L B H K)) (ec76064_4235_1_673 L B H K) (ec76064_4235_1_91 L B hL (ec76064_4235_1_681 L H K hh h))) (ec76064_4235_1_675 L B H K ec76064_4235_1_362 ec76064_4235_1_392 Bool.false Bool.true (ec76064_4235_1_672 L B H K (ec76064_4235_1_14 H) (ec76064_4235_1_3 B) ec76064_4235_1_229 ec76064_4235_1_290 (ec76064_4235_1_670 L B H K ec76064_4235_1_77 (ec76064_4235_1_14 H) (ec76064_4235_1_367 L H K) (ec76064_4235_1_566 L B H K)) (ec76064_4235_1_673 L B H K) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true H B hH (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le H OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_4235_1_664 L H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec76064_4235_1_108 L H).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules L).1) (ec76064_4235_1_680 L H K hh h))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_4235_1_674 L B H K) (ec76064_4235_1_166 K) (ec76064_4235_1_669 L H K) ec76064_4235_1_283 ec76064_4235_1_310 (ec76064_4235_1_670 L B H K ec76064_4235_1_133 (ec76064_4235_1_166 K) (ec76064_4235_1_668 L H K) (ec76064_4235_1_676 L B H K)) (ec76064_4235_1_671 L B H K ec76064_4235_1_181 (ec76064_4235_1_669 L H K) (ec76064_4235_1_480 L B H K) (ec76064_4235_1_513 L B H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec76064_4235_1_147 K) (ec76064_4235_1_666 L H K) (ec76064_4235_1_678 L H K h) (ec76064_4235_1_652 B K hB hBK))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] in
theorem ec76064_4235_1_683 :
    ∀ (L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K) :=
  fun (L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (hH : @LE.le.{0} Real Real.instLE H B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ @Classical.byContradiction (ec76064_4235_1_25 (ec76064_4235_1_332 L H K) (ec76064_4235_1_147 K)) (ec76064_4235_1_682 L B H K hB hL hh hH hBK)

omit [Fintype I] in
theorem ec76064_4235_1_686 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H B → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68)) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.bound I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68) (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K))) → @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (@Nat.cast.{0} Real Real.instNatCast m) → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) p → @OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.Concentrated I ec_h0 m p (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast m) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast p) m)) (ec76064_4235_1_332 L H K) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) (ec76064_4235_1_87 (ec76064_4235_1_43 L) (ec76064_4235_1_405 L H K)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec76064_4235_1_43 L) ec76064_4235_1_68) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (m p L : Nat) (B H K : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) (hL : @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast L) B) (hh : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H) (hH : @LE.le.{0} Real Real.instLE H B) (hBK : @LE.le.{0} Real Real.instLE (Real.exp (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) K) ↦ ec76064_4235_1_646 I ec_h0 m p L B H K hB hBK (ec76064_4235_1_683 L B H K hB hL hh hH hBK)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
@[reducible] noncomputable def ec70422_1646_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70422_1646_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_14

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) ec70422_1646_1_33

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) ec70422_1646_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_78

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_161

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_694 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec70422_1646_1_70) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec70422_1646_1_70 ec70422_1646_1_46 ec70422_1646_1_566

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_696 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec70422_1646_1_77) :=
  ec70422_1646_1_124 ec70422_1646_1_43 ec70422_1646_1_563

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_706 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_105) :=
  fun (K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_105 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_530 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_708 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_49) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_49 (ec70422_1646_1_87 K) (ec70422_1646_1_557 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_712 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec70422_1646_1_666 n I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_713 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_36 (ec70422_1646_1_666 n I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_730 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) ec70422_1646_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) ec70422_1646_1_68 ec70422_1646_1_388 ec70422_1646_1_414

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_826 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_20) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_71 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_713 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_828 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec70422_1646_1_773 n K I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_831 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70422_1646_1_13) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70422_1646_1_13 (ec70422_1646_1_81 I ec_h0) (ec70422_1646_1_712 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_832 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_120) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_120 (ec70422_1646_1_23 K) (ec70422_1646_1_708 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_843 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_56) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) ec70422_1646_1_56 (ec70422_1646_1_375 n) ec70422_1646_1_567

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_844 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_125) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_125 ec70422_1646_1_388 (ec70422_1646_1_522 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_846 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_119) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_119 ec70422_1646_1_388 (ec70422_1646_1_529 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_875 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_104) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) ec70422_1646_1_104 (ec70422_1646_1_12 n) (ec70422_1646_1_843 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_878 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_110) :=
  fun (K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_110 ec70422_1646_1_388 (ec70422_1646_1_680 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_890 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68040) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68040) ec70422_1646_1_101) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68040) ec70422_1646_1_101 (ec70422_1646_1_375 n) ec70422_1646_1_730

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_897 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_188) :=
  fun (K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_188 (ec70422_1646_1_141 I ec_h0) (ec70422_1646_1_846 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_932 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_192) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_192 (ec70422_1646_1_496 n) (ec70422_1646_1_706 K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_965 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70422_1646_1_52) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec70422_1646_1_52 (ec70422_1646_1_496 n) (ec70422_1646_1_831 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_966 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70422_1646_1_59) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_102 (ec70422_1646_1_496 n) (ec70422_1646_1_826 n I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_987 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_179) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) ec70422_1646_1_179 ec70422_1646_1_390 (ec70422_1646_1_875 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_988 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_155) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_155 (ec70422_1646_1_559 n) (ec70422_1646_1_832 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1002 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70422_1646_1_35) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec70422_1646_1_35 (ec70422_1646_1_642 n K) (ec70422_1646_1_828 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1015 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_217) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_217 (ec70422_1646_1_391 n) (ec70422_1646_1_897 K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1026 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45642365268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45642365268) ec70422_1646_1_161) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45642365268) ec70422_1646_1_161 (ec70422_1646_1_559 n) (ec70422_1646_1_878 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1029 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_232) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) ec70422_1646_1_232 ec70422_1646_1_43 (ec70422_1646_1_987 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1031 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700921888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921888) ec70422_1646_1_216) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700921888) ec70422_1646_1_216 (ec70422_1646_1_391 n) (ec70422_1646_1_932 n K I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1038 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910328400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910328400) ec70422_1646_1_164) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910328400) ec70422_1646_1_164 (ec70422_1646_1_810 n K I ec_h0) (ec70422_1646_1_844 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1043 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 77371031094407382818357248) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 77371031094407382818357248) ec70422_1646_1_250) :=
  fun (n K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 77371031094407382818357248) ec70422_1646_1_250 (ec70422_1646_1_391 n) (ec70422_1646_1_988 n K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1044 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3862684) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3862684) ec70422_1646_1_283) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3862684) ec70422_1646_1_283 ec70422_1646_1_46 (ec70422_1646_1_1029 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1049 :
    Real → Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7737123400859219351784652800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7737123400859219351784652800) ec70422_1646_1_278) :=
  fun (n K : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7737123400859219351784652800) ec70422_1646_1_278 (ec70422_1646_1_340 n) (ec70422_1646_1_1015 n K I ec_h0)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec23433_2402_1_91 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) {r : Real}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) r :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.one I ec_h0 A ec_h2 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_114 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) n)) (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_97 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec23433_2402_1_97 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_123 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_97 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec23433_2402_1_97 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_128 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LE.le.{0} Real Real.instLE n (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n_le r n I ec_h0 A ec_h2 C h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_137 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n0 I ec_h0 A ec_h2 C n r h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_138 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) r :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) ↦ @ec23433_2402_1_91 I A ec_h0 ec_h2 C n r h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_153 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec23433_2402_1_55 I A C) ec23433_2402_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast.{0} Real Real.instNatCast (ec23433_2402_1_55 I A C)) (@Nat.cast.{0} Real Real.instNatCast ec23433_2402_1_78)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec23433_2402_1_55 I A C) ec23433_2402_1_78

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_226 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_64)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_64)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_97 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_64) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec23433_2402_1_123 I A C ec23433_2402_1_64 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_227 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_76)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_97 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_76) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec23433_2402_1_123 I A C ec23433_2402_1_76 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_228 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_97 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec23433_2402_1_123 I A C ec23433_2402_1_68 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_229 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_97 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_97 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_97 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec23433_2402_1_97 I A C) ec23433_2402_1_68 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_230 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec23433_2402_1_228 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_231 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec23433_2402_1_227 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_232 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec23433_2402_1_97 I A C) ec23433_2402_1_64)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23433_2402_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec23433_2402_1_226 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_243 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat), @Eq.{1} Int (@Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Int (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Int (@Semiring.toNonAssocSemiring.{0} Int Int.instSemiring)))) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (ec23433_2402_1_215 I A C))) (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int (@Semiring.toMonoid.{0} Int Int.instSemiring)))) (@Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Int (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Int (@Semiring.toNonAssocSemiring.{0} Int Int.instSemiring)))) ℓ) (ec23433_2402_1_215 I A C)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Nat.cast_pow.{0} Int Int.instSemiring ℓ (ec23433_2402_1_215 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_259 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_244

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_249

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_251

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_266 :
    ∀ (r : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_62 d) :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_270 :
    ∀ (r : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_62 d) :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec23433_2402_1_62 (ec23433_2402_1_218 r)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_262

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_276

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_292 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_293 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_288

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_296 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_288

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_297 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_289

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_298 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_240 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_74 ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_240 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_74 ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_240 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_74 ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_240 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_240 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_74 ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_74 ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_240 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_74 ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_240 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_74 ℓ))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)).2.2.2.2.2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_299 :
    Nat :=
  ec23433_2402_1_295 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_301 :
    Nat :=
  ec23433_2402_1_293 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_302 :
    Nat :=
  ec23433_2402_1_296 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_303 :
    Nat :=
  ec23433_2402_1_297 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_304 :
    Nat :=
  ec23433_2402_1_292 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_306 :
    Nat :=
  ec23433_2402_1_294 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_311 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a b c : ZMod (ec23433_2402_1_307 I A C ℓ)}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a b → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) b c → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Eq.trans.{1} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_314 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_315 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_316 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_303

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_318 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_18

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_319 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_320 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_304

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_322 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_324 :
    Nat :=
  Nat.add (nat_lit 0) ec23433_2402_1_299

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_325 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (a : ZMod (ec23433_2402_1_307 I A C ℓ)), @Eq.{1} Prop (@Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a a) True :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @eq_self.{1} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_329 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {β : Type} {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → β), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @congrArg.{1, 1} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_332 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_336 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {f g : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop}, @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → Prop) f g → ∀ (a : ZMod (ec23433_2402_1_307 I A C ℓ)), @Eq.{1} Prop (f a) (g a) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @congrFun'.{1, 1} (ZMod (ec23433_2402_1_307 I A C ℓ)) Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_337 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ec23433_2402_1_329 I A C ℓ Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_339 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_66

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_340 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_69

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_341 :
    Nat :=
  Nat.mul (nat_lit 594) ec23433_2402_1_332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_344 :
    Nat :=
  Nat.mul (nat_lit 594) ec23433_2402_1_318

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_347 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_69

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_348 :
    Nat :=
  Nat.mul (nat_lit 594) ec23433_2402_1_319

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_349 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_79

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_350 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_66

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_351 :
    Nat :=
  Nat.mul (nat_lit 1) ec23433_2402_1_315

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_354 :
    Nat :=
  ec23433_2402_1_22 ec23433_2402_1_324

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_355 :
    Nat :=
  ec23433_2402_1_4 ec23433_2402_1_320

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_357 :
    Nat :=
  ec23433_2402_1_10 ec23433_2402_1_316

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_358 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_362 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_99

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_363 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_364 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_103

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_367 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_99

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_369 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_90

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_376 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_378 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_379 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_149

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_380 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_149

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_382 :
    Nat :=
  Nat.mul (nat_lit 4) ec23433_2402_1_369

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_384 :
    Nat :=
  Nat.mul (nat_lit 2) ec23433_2402_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_386 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_387 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_132

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_393 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_164

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_394 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_183

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_396 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_265 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_265 I A C) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_265 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_265 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_265 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_265 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_265 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_265 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_265 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_265 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_265 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_265 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_398 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_192 r ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_192 r ℓ)))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_399 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_163

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_400 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_183

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_401 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_164

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_402 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_403 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_404 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_163

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_407 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_269 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_269 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_192 r ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_192 r ℓ)))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ (ec23433_2402_1_398 I A C r ℓ).2.2.2.2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_408 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_189

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_409 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_268 I A C) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_268 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE (ec23433_2402_1_192 r ℓ) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_268 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ (ec23433_2402_1_402 I A C r ℓ).2.2.2.2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_410 :
    Nat :=
  Nat.mul (nat_lit 4) ec23433_2402_1_393

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_411 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_197

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_413 :
    Nat :=
  Nat.mul (nat_lit 12) ec23433_2402_1_401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_414 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_193

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_415 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_417 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_197

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_418 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_193

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_425 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368 ec23433_2402_1_77 ec23433_2402_1_368 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_428 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_429 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_432 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_433 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_206

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_434 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_436 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_210

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_441 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_269 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ (ec23433_2402_1_403 I A C r ℓ).2.2.2.2.2.2.2.2.2.2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_442 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_443 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_444 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_445 :
    Nat :=
  Nat.mul (nat_lit 2) ec23433_2402_1_434

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_447 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_449 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_225

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_450 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_219

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_452 :
    Nat :=
  Nat.mul (nat_lit 12) ec23433_2402_1_429

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_454 :
    ∀ (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) d t :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_139 (ec23433_2402_1_377 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_455 :
    ∀ (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_95 d) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_142 (ec23433_2402_1_377 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_461 :
    ∀ (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_151 (ec23433_2402_1_377 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_462 :
    ∀ (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_95 d) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_141 (ec23433_2402_1_377 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_464 :
    ∀ (r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_456 r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_456 r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_456 r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_456 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_467 :
    ∀ (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_456 r ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23433_2402_1_456 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_468 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_102 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_470 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_471 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_242

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_472 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_102 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_474 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_475 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_234

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_476 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_477 :
    ∀ (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_456 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_456 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_478 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_234

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_481 :
    ∀ (r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_456 r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_456 r ℓ) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_456 r ℓ) (Nat.add k l) Bool.false :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_456 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_482 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_242

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_483 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_241

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_484 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_473 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_473 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_473 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23433_2402_1_473 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_485 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_473 I A C) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_473 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_473 I A C) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_473 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_487 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_249

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_488 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_244

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_491 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_251

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_492 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_251

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_493 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_244

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_494 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_249

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_496 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_262

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_497 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_262

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_500 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_502 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_259

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_503 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_505 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_261

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_506 :
    Nat :=
  ec23433_2402_1_295 ec23433_2402_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_508 :
    Nat :=
  Nat.mul (nat_lit 1) ec23433_2402_1_500

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_509 :
    Nat :=
  ec23433_2402_1_297 ec23433_2402_1_275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_510 :
    Nat :=
  ec23433_2402_1_294 ec23433_2402_1_275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_511 :
    Nat :=
  ec23433_2402_1_296 ec23433_2402_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_512 :
    Nat :=
  Nat.mul (nat_lit 1) ec23433_2402_1_503

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_513 :
    Nat :=
  ec23433_2402_1_293 ec23433_2402_1_276

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_515 :
    Nat :=
  Nat.mul (nat_lit 1) ec23433_2402_1_496

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_516 :
    Nat :=
  ec23433_2402_1_292 ec23433_2402_1_276

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_517 :
    Nat :=
  Nat.mul (nat_lit 256) ec23433_2402_1_506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_518 :
    Nat :=
  Nat.mul (nat_lit 256) ec23433_2402_1_509

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_521 :
    Nat :=
  Nat.mul (nat_lit 256) ec23433_2402_1_516

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_526 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_527 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_530 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_95 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_142 (ec23433_2402_1_498 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_531 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_151 (ec23433_2402_1_498 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_532 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_101 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_533 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_139 (ec23433_2402_1_498 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_534 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_95 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_141 (ec23433_2402_1_498 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_535 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_101 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_538 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_529 I A C) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_529 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_529 I A C) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_529 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_539 :
    Nat :=
  Nat.add ec23433_2402_1_306 ec23433_2402_1_314

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_540 :
    Nat :=
  Nat.add ec23433_2402_1_301 ec23433_2402_1_322

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_541 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_529 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23433_2402_1_529 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_542 :
    Nat :=
  Nat.add ec23433_2402_1_302 ec23433_2402_1_315

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_543 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) {a₁ a₂ : ZMod (ec23433_2402_1_307 I A C ℓ)} (f : ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) → Prop), @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ)) a₁ a₂ → @Eq.{1} (ZMod (ec23433_2402_1_307 I A C ℓ) → Prop) (f a₁) (f a₂) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ec23433_2402_1_329 I A C ℓ (ZMod (ec23433_2402_1_307 I A C ℓ) → Prop)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_545 :
    Nat :=
  ec23433_2402_1_10 ec23433_2402_1_539

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_546 :
    Nat :=
  ec23433_2402_1_4 ec23433_2402_1_540

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_547 :
    Nat :=
  ec23433_2402_1_22 ec23433_2402_1_542

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_551 :
    Nat :=
  Nat.add ec23433_2402_1_364 ec23433_2402_1_387

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_552 :
    Nat :=
  Nat.add ec23433_2402_1_362 ec23433_2402_1_380

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_553 :
    Nat :=
  Nat.add ec23433_2402_1_340 ec23433_2402_1_399

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_554 :
    Nat :=
  Nat.add ec23433_2402_1_394 ec23433_2402_1_339

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_558 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_553

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_559 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat), Nat.Prime ℓ → Fact (@LT.lt.{0} Nat instLTNat ec23433_2402_1_78 (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Fact.mk (@LT.lt.{0} Nat instLTNat ec23433_2402_1_78 (ec23433_2402_1_307 I A C ℓ)) (@one_lt_pow₀.{0} Nat Nat.instMonoidWithZero Nat.instPreorder ℓ Nat.instZeroLEOneClass (@IsOrderedRing.toPosMulMono.{0} Nat Nat.instSemiring Nat.instPartialOrder (@IsStrictOrderedRing.toIsOrderedRing.{0} Nat Nat.instSemiring Nat.instPartialOrder Nat.instIsStrictOrderedRing)) (ec23433_2402_1_28 ℓ hp) (ec23433_2402_1_215 I A C) (Nat.succ_ne_zero (ec23433_2402_1_55 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_560 :
    Nat :=
  Nat.add ec23433_2402_1_413 ec23433_2402_1_367

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_563 :
    Nat :=
  Nat.add ec23433_2402_1_382 ec23433_2402_1_400

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_564 :
    Nat :=
  Nat.add ec23433_2402_1_432 ec23433_2402_1_350

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_566 :
    Nat :=
  Nat.add ec23433_2402_1_378 ec23433_2402_1_415

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_567 :
    Nat :=
  Nat.add ec23433_2402_1_418 ec23433_2402_1_386

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_568 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_563

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_569 :
    Nat :=
  ec23433_2402_1_38 ec23433_2402_1_560

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_570 :
    Nat :=
  Nat.add ec23433_2402_1_428 ec23433_2402_1_379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_572 :
    Nat :=
  Nat.add ec23433_2402_1_433 ec23433_2402_1_384

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_573 :
    Nat :=
  Nat.add ec23433_2402_1_452 ec23433_2402_1_363

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_574 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_566

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_576 :
    Nat :=
  Nat.add ec23433_2402_1_319 ec23433_2402_1_502

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_577 :
    Nat :=
  Nat.add ec23433_2402_1_332 ec23433_2402_1_505

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_578 :
    Nat :=
  Nat.add ec23433_2402_1_478 ec23433_2402_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_579 :
    Nat :=
  Nat.add ec23433_2402_1_318 ec23433_2402_1_497

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_581 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_572

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_582 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_573

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_584 :
    Nat :=
  Nat.add ec23433_2402_1_436 ec23433_2402_1_410

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_585 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_579

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_586 :
    Nat :=
  ec23433_2402_1_2 ec23433_2402_1_576

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_587 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_578

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_588 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_577

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_589 :
    Nat :=
  Nat.add ec23433_2402_1_476 ec23433_2402_1_393

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_590 :
    Nat :=
  Nat.add ec23433_2402_1_414 ec23433_2402_1_445

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_591 :
    Nat :=
  ec23433_2402_1_38 ec23433_2402_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_593 :
    Nat :=
  Nat.add ec23433_2402_1_348 ec23433_2402_1_521

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_594 :
    Nat :=
  Nat.add ec23433_2402_1_341 ec23433_2402_1_517

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_595 :
    Nat :=
  Nat.add ec23433_2402_1_344 ec23433_2402_1_518

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_596 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) {a b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_437 I A C r ℓ) a → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_440 I A C r ℓ) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mul (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_597 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_589

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_599 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_590

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_603 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @id.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_390 I A C ℓ) (ec23433_2402_1_446 I A C r ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_604 :
    Nat :=
  Nat.add ec23433_2402_1_471 ec23433_2402_1_434

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_605 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec23433_2402_1_593

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_611 :
    Nat :=
  Nat.add ec23433_2402_1_447 ec23433_2402_1_483

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_613 :
    Nat :=
  Nat.add ec23433_2402_1_449 ec23433_2402_1_482

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_616 :
    Nat :=
  Nat.add ec23433_2402_1_443 ec23433_2402_1_475

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_617 :
    Nat :=
  ec23433_2402_1_2 ec23433_2402_1_604

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_619 :
    Nat :=
  Nat.add ec23433_2402_1_488 ec23433_2402_1_444

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_621 :
    Nat :=
  Nat.add ec23433_2402_1_487 ec23433_2402_1_442

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_623 :
    Nat :=
  Nat.add ec23433_2402_1_492 ec23433_2402_1_450

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_624 :
    Nat :=
  ec23433_2402_1_2 ec23433_2402_1_613

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_626 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_616

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_627 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_611

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_628 :
    Nat :=
  ec23433_2402_1_2 ec23433_2402_1_619

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_629 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_621

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_630 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_632 :
    Nat :=
  Nat.add ec23433_2402_1_355 ec23433_2402_1_546

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_633 :
    Nat :=
  Nat.add ec23433_2402_1_357 ec23433_2402_1_545

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_634 :
    Nat :=
  Nat.add ec23433_2402_1_354 ec23433_2402_1_547

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_640 :
    Nat :=
  Nat.add ec23433_2402_1_515 ec23433_2402_1_510

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_641 :
    Nat :=
  Nat.add ec23433_2402_1_512 ec23433_2402_1_511

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_642 :
    Nat :=
  Nat.add ec23433_2402_1_508 ec23433_2402_1_513

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_643 :
    Nat :=
  Nat.add ec23433_2402_1_552 ec23433_2402_1_349

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_644 :
    Nat :=
  Nat.add ec23433_2402_1_551 ec23433_2402_1_347

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_645 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_644

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_646 :
    Nat :=
  ec23433_2402_1_38 ec23433_2402_1_643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_648 :
    Nat :=
  Nat.add ec23433_2402_1_554 ec23433_2402_1_376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_649 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_648

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_650 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat), Nat.Prime ℓ → @NeZero.{0} Nat ec23433_2402_1_15 (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @NeZero.of_gt'.{0} Nat (ec23433_2402_1_307 I A C ℓ) ec23433_2402_1_15 Nat.instPreorder (@LinearOrderedCommMonoidWithZero.toIsBotZeroClass.{0} Nat Nat.instLinearOrderedCommMonoidWithZero) Nat.instOne (ec23433_2402_1_559 I A C ℓ hp)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_651 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368 ec23433_2402_1_26 ec23433_2402_1_165 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368 ec23433_2402_1_26 ec23433_2402_1_236 ec23433_2402_1_165 ec23433_2402_1_425

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_652 :
    Nat :=
  Nat.add ec23433_2402_1_408 ec23433_2402_1_564

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_653 :
    Nat :=
  Nat.add ec23433_2402_1_404 ec23433_2402_1_567

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_654 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (ec23433_2402_1_192 r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.mono r (ec23433_2402_1_192 r ℓ) n I ec_h0 A ec_h2 C h (@le_add_of_nonneg_left.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) Real.instLE (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) r (ec23433_2402_1_74 ℓ) (ec23433_2402_1_575 ℓ hp))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_656 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_657 :
    Nat :=
  ec23433_2402_1_5 ec23433_2402_1_653

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_661 :
    Nat :=
  Nat.add ec23433_2402_1_411 ec23433_2402_1_570

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_665 :
    Nat :=
  ec23433_2402_1_38 ec23433_2402_1_661

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_666 :
    ∀ (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) ec23433_2402_1_59 (ec23433_2402_1_217 r ℓ) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_454 r ℓ ec23433_2402_1_59 (ec23433_2402_1_192 r ℓ) (ec23433_2402_1_217 r ℓ) (ec23433_2402_1_461 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_667 :
    ∀ (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23433_2402_1_192 r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_95 ec23433_2402_1_59) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_462 r ℓ ec23433_2402_1_59 (ec23433_2402_1_192 r ℓ) (ec23433_2402_1_217 r ℓ) (ec23433_2402_1_461 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_668 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) ec23433_2402_1_57 (ec23433_2402_1_254 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_470 I A C ec23433_2402_1_57 ec23433_2402_1_119 (ec23433_2402_1_254 I A C) (ec23433_2402_1_474 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_672 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_622 I A C r ℓ) a → @LE.le.{0} Real Real.instLE (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec23433_2402_1_439 I A C r ℓ) a :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_439 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_683 :
    Nat :=
  Nat.add ec23433_2402_1_642 ec23433_2402_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_684 :
    Nat :=
  Nat.add ec23433_2402_1_640 ec23433_2402_1_491

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_685 :
    Nat :=
  Nat.add ec23433_2402_1_641 ec23433_2402_1_494

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_689 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_684

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_690 :
    Nat :=
  ec23433_2402_1_30 ec23433_2402_1_685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_691 :
    Nat :=
  ec23433_2402_1_2 ec23433_2402_1_683

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_693 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r → ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_192 r ℓ) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n r) (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ ec23433_2402_1_112 (ec23433_2402_1_192 r ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (@ec23433_2402_1_91 I A ec_h0 ec_h2 C n (ec23433_2402_1_192 r ℓ) (ec23433_2402_1_654 I A ec_h0 ec_h2 C n r h ℓ hp))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_694 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)) (ec23433_2402_1_97 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_101 ec23433_2402_1_71) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_532 I A C ec23433_2402_1_71 (ec23433_2402_1_97 I A C) (ec23433_2402_1_374 I A C) (ec23433_2402_1_527 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_695 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) ec23433_2402_1_71 (ec23433_2402_1_374 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_526 I A C ec23433_2402_1_71 (ec23433_2402_1_97 I A C) (ec23433_2402_1_374 I A C) (ec23433_2402_1_527 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_696 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) ec23433_2402_1_59 (ec23433_2402_1_372 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_533 I A C ec23433_2402_1_59 (ec23433_2402_1_97 I A C) (ec23433_2402_1_372 I A C) (ec23433_2402_1_531 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_699 :
    Nat :=
  Nat.add ec23433_2402_1_558 ec23433_2402_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_700 :
    Nat :=
  Nat.add ec23433_2402_1_586 ec23433_2402_1_605

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_701 :
    Nat :=
  Nat.add ec23433_2402_1_588 ec23433_2402_1_627

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_702 :
    Nat :=
  Nat.add ec23433_2402_1_581 ec23433_2402_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_703 :
    Nat :=
  Nat.add ec23433_2402_1_585 ec23433_2402_1_626

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_705 :
    Nat :=
  Nat.add ec23433_2402_1_591 ec23433_2402_1_629

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_706 :
    ∀ (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ) ec23433_2402_1_27 (ec23433_2402_1_84 r) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_454 r ℓ ec23433_2402_1_27 (ec23433_2402_1_87 ℓ) (ec23433_2402_1_84 r) (ec23433_2402_1_666 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_707 :
    ∀ (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ)) (ec23433_2402_1_87 ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_95 ec23433_2402_1_27) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_455 r ℓ ec23433_2402_1_27 (ec23433_2402_1_87 ℓ) (ec23433_2402_1_84 r) (ec23433_2402_1_666 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_708 :
    Nat :=
  Nat.add ec23433_2402_1_594 ec23433_2402_1_634

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_709 :
    Nat :=
  Nat.add ec23433_2402_1_599 ec23433_2402_1_628

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_710 :
    Nat :=
  Nat.add ec23433_2402_1_595 ec23433_2402_1_633

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_711 :
    Nat :=
  Nat.add ec23433_2402_1_624 ec23433_2402_1_617

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_713 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C) ec23433_2402_1_19 ec23433_2402_1_178 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_470 I A C ec23433_2402_1_19 (ec23433_2402_1_97 I A C) ec23433_2402_1_178 (ec23433_2402_1_668 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_715 :
    Nat :=
  Nat.add ec23433_2402_1_587 ec23433_2402_1_649

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_718 :
    Nat :=
  Nat.add ec23433_2402_1_656 ec23433_2402_1_574

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_724 :
    Nat :=
  Nat.add ec23433_2402_1_657 ec23433_2402_1_645

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_727 :
    Nat :=
  Nat.add ec23433_2402_1_646 ec23433_2402_1_665

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_728 :
    ∀ (r : Real) (ℓ : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_377 r ℓ)) r (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_95 (nat_lit 1)) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_455 r ℓ (nat_lit 1) r (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23433_2402_1_706 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_731 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)) ec23433_2402_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_102 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_472 I A C (nat_lit 1) ec23433_2402_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec23433_2402_1_713 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_733 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23433_2402_1_95 (ec23433_2402_1_498 I A C) ec23433_2402_1_27 (ec23433_2402_1_264 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_533 I A C ec23433_2402_1_27 ec23433_2402_1_119 (ec23433_2402_1_264 I A C) (ec23433_2402_1_696 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_735 :
    Nat :=
  Nat.add ec23433_2402_1_568 ec23433_2402_1_702

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_736 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_737 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23433_2402_1_127 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_738 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23433_2402_1_127 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_739 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_740 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C) ec23433_2402_1_8 (ec23433_2402_1_271 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_526 I A C ec23433_2402_1_8 ec23433_2402_1_119 (ec23433_2402_1_271 I A C) (ec23433_2402_1_695 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_741 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_734 I A C r ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23433_2402_1_734 I A C r ℓ) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_734 I A C r ℓ) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23433_2402_1_734 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_742 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ k l : Nat) («s» t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_734 I A C r ℓ) k «s» → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_734 I A C r ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23433_2402_1_734 I A C r ℓ) (Nat.add k l) (Bool.or «s» t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23433_2402_1_734 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_743 :
    Nat :=
  Nat.add ec23433_2402_1_569 ec23433_2402_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_745 :
    Nat :=
  Nat.add ec23433_2402_1_582 ec23433_2402_1_709

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_756 :
    Nat :=
  Nat.add ec23433_2402_1_597 ec23433_2402_1_727

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_757 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_250) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_250 (ec23433_2402_1_246 I A C) (ec23433_2402_1_750 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_758 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_602 I A C ℓ (ec23433_2402_1_321 I A C ℓ (@Distrib.toMul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonUnitalNonAssocSemiring.toDistrib.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonAssocRing.toNonUnitalNonAssocRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_759 :
    Nat :=
  Nat.add ec23433_2402_1_691 ec23433_2402_1_700

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_760 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_241) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_241 (ec23433_2402_1_11 n) (ec23433_2402_1_754 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_761 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_234) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_234 (ec23433_2402_1_11 n) (ec23433_2402_1_753 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_762 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_242) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_242 (ec23433_2402_1_11 n) (ec23433_2402_1_755 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_763 :
    Nat :=
  Nat.add ec23433_2402_1_689 ec23433_2402_1_703

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_764 :
    Nat :=
  Nat.add ec23433_2402_1_690 ec23433_2402_1_701

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_773 :
    Nat :=
  Nat.add ec23433_2402_1_715 ec23433_2402_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_775 :
    Nat :=
  Nat.add ec23433_2402_1_711 ec23433_2402_1_724

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_780 :
    Nat :=
  Nat.add ec23433_2402_1_699 ec23433_2402_1_745

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_781 :
    Nat :=
  Nat.add ec23433_2402_1_710 ec23433_2402_1_735

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_810 :
    Nat :=
  Nat.add ec23433_2402_1_708 ec23433_2402_1_743

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_843 :
    Nat :=
  Nat.add ec23433_2402_1_764 ec23433_2402_1_756

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_845 :
    Nat :=
  Nat.add ec23433_2402_1_763 ec23433_2402_1_773

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_846 :
    Nat :=
  Nat.add ec23433_2402_1_759 ec23433_2402_1_775

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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
theorem ec9403_3318_1_1341 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9403_3318_1_70) (Nat.mul (nat_lit 256) ec9403_3318_1_616) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1172 I A ec_h2 C n H ec9403_3318_1_70 ec9403_3318_1_616 (nat_lit 256) (ec9403_3318_1_1328 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1511 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4398046511224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4398046511224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4398046511224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4398046511224) ec9403_3318_1_447 (ec9403_3318_1_1138 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_447 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1144 I A ec_h2 C H

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

lemma low_nn : 0 ≤ g.low := sub_nonneg.mpr g.hd

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end


