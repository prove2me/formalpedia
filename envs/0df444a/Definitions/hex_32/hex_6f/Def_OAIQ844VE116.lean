-- Prove2me | Definitions.hex_32.hex_6f.Def_OAIQ844VE116
-- name    : OAIQ844VE116
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:42.138597+00:00
-- url     : https://prove2.me/theorems/326fd62e-09c1-55b5-9ce4-aecff26db43b
-- title:
--   Definitions bundle OAIQ844VE116 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 646 declarations of OpenAI's Lean: 289 definitions, 1 inductive type or structure and 356 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1028`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1045`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1319`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1334`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_196`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_224`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_233`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_249`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_255`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_257`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_272`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_273`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_278`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_285`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_288` and 250 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Vojta_Geometry_WittTransition_ImplicitCoordinates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/ImplicitCoordinates.lean), [`Vojta_Geometry_WittTransition_SlotEnergy`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/SlotEnergy.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE086`, `OAIQ844VE088`, `OAIQ844VE089`, `OAIQ844VE090`, `OAIQ844VE091` and `OAIQ844VE093` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE130`, `OAIQ844VE131`, `OAIQ844VE132` and `OAIQ844VE133`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
import Definitions.hex_1c.hex_24.Def_OAIQ844VE089
import Definitions.hex_87.hex_e1.Def_OAIQ844VE090
import Definitions.hex_07.hex_40.Def_OAIQ844VE091
import Definitions.hex_98.hex_fd.Def_OAIQ844VE093

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec76064_1669_1_838 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_58 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_395) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_395 (ec76064_1669_1_58 L) (ec76064_1669_1_802 L B) (ec76064_1669_1_831 L B)

omit [Fintype I] in
theorem ec76064_1669_1_848 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_622 L) ec76064_1669_1_647 → @Eq.{1} Real (ec76064_1669_1_499 L) (ec76064_1669_1_622 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_595 ec76064_1669_1_647) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_499 L) (ec76064_1669_1_622 L) ec76064_1669_1_595 ec76064_1669_1_647 (ec76064_1669_1_809 L B ec76064_1669_1_367 (ec76064_1669_1_499 L) (ec76064_1669_1_799 L B) (ec76064_1669_1_845 L B))

omit [Fintype I] in
theorem ec76064_1669_1_852 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_341 ec76064_1669_1_436) Bool.false :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_775 L B ec76064_1669_1_291 (ec76064_1669_1_15 B) ec76064_1669_1_341 ec76064_1669_1_436 (ec76064_1669_1_764 L B (nat_lit 1) ec76064_1669_1_291 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15528748)) (ec76064_1669_1_843 L B)) (ec76064_1669_1_830 L B) (ec76064_1669_1_823 B hB)

omit [Fintype I] in
theorem ec76064_1669_1_853 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_525 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_349) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_349 (ec76064_1669_1_525 L) (ec76064_1669_1_796 L B) (ec76064_1669_1_846 L B)

omit [Fintype I] in
theorem ec76064_1669_1_855 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_525 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_349) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_349 (ec76064_1669_1_525 L) (ec76064_1669_1_796 L B) (ec76064_1669_1_846 L B)

omit [Fintype I] in
theorem ec76064_1669_1_856 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.mul (Nat.succ (nat_lit 345599)) ec76064_1669_1_598) Bool.false :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_773 L B ec76064_1669_1_598 Bool.false (nat_lit 345599) (ec76064_1669_1_852 L B hB)

omit [Fintype I] in
theorem ec76064_1669_1_863 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_499 L) ec76064_1669_1_597 → @Eq.{1} Real (ec76064_1669_1_525 L) (ec76064_1669_1_499 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_594 ec76064_1669_1_597) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_525 L) (ec76064_1669_1_499 L) ec76064_1669_1_594 ec76064_1669_1_597 (ec76064_1669_1_853 L B)

omit [Fintype I] in
theorem ec76064_1669_1_871 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_309 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_340) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_340 (ec76064_1669_1_309 L) (ec76064_1669_1_795 L B) (ec76064_1669_1_854 L B)

omit [Fintype I] in
theorem ec76064_1669_1_880 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_305 L) ec76064_1669_1_607 → @Eq.{1} Real (ec76064_1669_1_309 L) (ec76064_1669_1_305 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_589 ec76064_1669_1_607) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_309 L) (ec76064_1669_1_305 L) ec76064_1669_1_589 ec76064_1669_1_607 (ec76064_1669_1_871 L B)

omit [Fintype I] in
theorem ec76064_1669_1_883 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_517 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_322) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_322 (ec76064_1669_1_517 L) (ec76064_1669_1_792 L B) (ec76064_1669_1_872 L B)

omit [Fintype I] in
theorem ec76064_1669_1_885 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_305 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_1669_1_58 L)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_611 ec76064_1669_1_626) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_305 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec76064_1669_1_58 L)) ec76064_1669_1_611 ec76064_1669_1_626 (ec76064_1669_1_809 L B ec76064_1669_1_386 (ec76064_1669_1_305 L) (ec76064_1669_1_801 L B) (ec76064_1669_1_837 L B)) (ec76064_1669_1_815 L B (ec76064_1669_1_58 L) ec76064_1669_1_621 (nat_lit 2) (ec76064_1669_1_838 L B))

omit [Fintype I] in
theorem ec76064_1669_1_886 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_611 ec76064_1669_1_626) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_885 L B (ec76064_1669_1_244 L).1

omit [Fintype I] in
theorem ec76064_1669_1_891 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_525 L) ec76064_1669_1_592 → @Eq.{1} Real (ec76064_1669_1_517 L) (ec76064_1669_1_525 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_585 ec76064_1669_1_592) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_517 L) (ec76064_1669_1_525 L) ec76064_1669_1_585 ec76064_1669_1_592 (ec76064_1669_1_883 L B)

omit [Fintype I] in
theorem ec76064_1669_1_895 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_712) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_712 Bool.false (nat_lit 13107199) (ec76064_1669_1_886 L B)

omit [Fintype I] in
theorem ec76064_1669_1_897 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_631 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_308) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_308 (ec76064_1669_1_631 L) (ec76064_1669_1_788 L B) (ec76064_1669_1_884 L B)

omit [Fintype I] in
theorem ec76064_1669_1_898 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_631 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_308) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_308 (ec76064_1669_1_631 L) (ec76064_1669_1_788 L B) (ec76064_1669_1_884 L B)

omit [Fintype I] in
theorem ec76064_1669_1_901 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_638 L) ec76064_1669_1_576 → @Eq.{1} Real (ec76064_1669_1_631 L) (ec76064_1669_1_638 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_579 ec76064_1669_1_576) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_631 L) (ec76064_1669_1_638 L) ec76064_1669_1_579 ec76064_1669_1_576 (ec76064_1669_1_897 L B)

omit [Fintype I] in
theorem ec76064_1669_1_903 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_638 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_298) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_298 (ec76064_1669_1_638 L) (ec76064_1669_1_778 L B) (ec76064_1669_1_896 L B)

omit [Fintype I] in
theorem ec76064_1669_1_908 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_15 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_282) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_282 (ec76064_1669_1_15 B) (ec76064_1669_1_763 L B) (ec76064_1669_1_905 L B)

omit [Fintype I] in
theorem ec76064_1669_1_910 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_15 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_282) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_282 (ec76064_1669_1_15 B) (ec76064_1669_1_763 L B) (ec76064_1669_1_905 L B)

omit [Fintype I] in
theorem ec76064_1669_1_914 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_1669_1_15 B))) (Nat.mul (nat_lit 8) ec76064_1669_1_568) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_818 L B (ec76064_1669_1_15 B) ec76064_1669_1_568 (nat_lit 8) (ec76064_1669_1_908 L B)

omit [Fintype I] in
theorem ec76064_1669_1_917 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_289 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_266) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_266 (ec76064_1669_1_289 B) (ec76064_1669_1_755 L B) (ec76064_1669_1_909 L B)

omit [Fintype I] in
theorem ec76064_1669_1_920 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_309 L) (ec76064_1669_1_305 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_589 ec76064_1669_1_607) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_880 L B (ec76064_1669_1_806 L B ec76064_1669_1_386 (ec76064_1669_1_305 L) (ec76064_1669_1_801 L B) (ec76064_1669_1_837 L B))

omit [Fintype I] in
theorem ec76064_1669_1_921 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_589 ec76064_1669_1_607) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_920 L B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec76064_1669_1_299 L) (ec76064_1669_1_295 L) (ec76064_1669_1_76 L))

omit [Fintype I] in
theorem ec76064_1669_1_922 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_289 B) ec76064_1669_1_550 → @Eq.{1} Real (ec76064_1669_1_289 B) (ec76064_1669_1_49 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_575 ec76064_1669_1_550) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_819 L B (ec76064_1669_1_49 B) (ec76064_1669_1_289 B) ec76064_1669_1_575 ec76064_1669_1_550 (ec76064_1669_1_914 L B)

omit [Fintype I] in
theorem ec76064_1669_1_923 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_525 L) (ec76064_1669_1_499 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_594 ec76064_1669_1_597) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_863 L B (ec76064_1669_1_806 L B ec76064_1669_1_367 (ec76064_1669_1_499 L) (ec76064_1669_1_799 L B) (ec76064_1669_1_845 L B))

omit [Fintype I] in
theorem ec76064_1669_1_924 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_594 ec76064_1669_1_597) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_923 L B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec76064_1669_1_258 L) (ec76064_1669_1_326 L)).2.2.1

omit [Fintype I] in
theorem ec76064_1669_1_926 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_271 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_256) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_256 (ec76064_1669_1_271 B) (ec76064_1669_1_750 L B) (ec76064_1669_1_915 L B)

omit [Fintype I] in
theorem ec76064_1669_1_929 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_702) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_702 Bool.false (nat_lit 13107199) (ec76064_1669_1_921 L B)

omit [Fintype I] in
theorem ec76064_1669_1_930 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_703) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_703 Bool.false (nat_lit 13107199) (ec76064_1669_1_924 L B)

omit [Fintype I] in
theorem ec76064_1669_1_933 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_297 B) ec76064_1669_1_493 → @Eq.{1} Real (ec76064_1669_1_297 B) (ec76064_1669_1_271 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_524 ec76064_1669_1_493) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_819 L B (ec76064_1669_1_271 B) (ec76064_1669_1_297 B) ec76064_1669_1_524 ec76064_1669_1_493 (ec76064_1669_1_926 L B)

omit [Fintype I] in
theorem ec76064_1669_1_934 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_297 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_212) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_212 (ec76064_1669_1_297 B) (ec76064_1669_1_734 L) (ec76064_1669_1_928 L B)

omit [Fintype I] in
theorem ec76064_1669_1_936 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_297 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_212) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_212 (ec76064_1669_1_297 B) (ec76064_1669_1_734 L) (ec76064_1669_1_928 L B)

omit [Fintype I] in
theorem ec76064_1669_1_937 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_616 ec76064_1669_1_617) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_868 L B (ec76064_1669_1_856 L B hB)

omit [Fintype I] in
theorem ec76064_1669_1_939 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_756 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_706 ec76064_1669_1_756) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_706 ec76064_1669_1_756 Bool.false Bool.false (ec76064_1669_1_929 L B)

omit [Fintype I] in
theorem ec76064_1669_1_940 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_705 ec76064_1669_1_714) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_705 ec76064_1669_1_714 Bool.false Bool.false (ec76064_1669_1_930 L B)

omit [Fintype I] in
theorem ec76064_1669_1_941 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_631 L) ec76064_1669_1_578 → @LT.lt.{0} Real Real.instLT (ec76064_1669_1_297 B) (ec76064_1669_1_631 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_495 ec76064_1669_1_578) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_816 L B (ec76064_1669_1_297 B) (ec76064_1669_1_631 L) ec76064_1669_1_495 ec76064_1669_1_578 (ec76064_1669_1_936 L B)

omit [Fintype I] in
theorem ec76064_1669_1_945 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (ec76064_1669_1_58 L) (ec76064_1669_1_15 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_620 ec76064_1669_1_569) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_814 L B (ec76064_1669_1_58 L) (ec76064_1669_1_15 B) ec76064_1669_1_620 ec76064_1669_1_569 (ec76064_1669_1_809 L B ec76064_1669_1_395 (ec76064_1669_1_58 L) (ec76064_1669_1_802 L B) (ec76064_1669_1_831 L B)) (ec76064_1669_1_910 L B)

omit [Fintype I] in
theorem ec76064_1669_1_952 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_448 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_113) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_113 (ec76064_1669_1_448 L) (ec76064_1669_1_692 L) (ec76064_1669_1_942 L B)

omit [Fintype I] in
theorem ec76064_1669_1_953 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_517 L) (ec76064_1669_1_525 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_585 ec76064_1669_1_592) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_891 L B (ec76064_1669_1_855 L B)

omit [Fintype I] in
theorem ec76064_1669_1_954 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_380 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_68) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_68 (ec76064_1669_1_380 L) (ec76064_1669_1_641 L) (ec76064_1669_1_950 L B)

omit [Fintype I] in
theorem ec76064_1669_1_956 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_380 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_68) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_68 (ec76064_1669_1_380 L) (ec76064_1669_1_641 L) (ec76064_1669_1_950 L B)

omit [Fintype I] in
theorem ec76064_1669_1_959 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_585 ec76064_1669_1_592) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_953 L B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec76064_1669_1_497 L) (ec76064_1669_1_492 L) (ec76064_1669_1_418 L))

omit [Fintype I] in
theorem ec76064_1669_1_961 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) ec76064_1669_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_30) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_30 ec76064_1669_1_296 (ec76064_1669_1_554 L) (ec76064_1669_1_955 L B)

omit [Fintype I] in
theorem ec76064_1669_1_962 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1669_1_296) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_30) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_30 ec76064_1669_1_296 (ec76064_1669_1_554 L) (ec76064_1669_1_955 L B)

omit [Fintype I] in
theorem ec76064_1669_1_964 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_272 L) ec76064_1669_1_623 → @Eq.{1} Real (ec76064_1669_1_380 L) (ec76064_1669_1_272 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_467 ec76064_1669_1_623) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_380 L) (ec76064_1669_1_272 L) ec76064_1669_1_467 ec76064_1669_1_623 (ec76064_1669_1_956 L B)

omit [Fintype I] in
theorem ec76064_1669_1_965 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_699) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_699 Bool.false (nat_lit 13107199) (ec76064_1669_1_959 L B)

omit [Fintype I] in
theorem ec76064_1669_1_969 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_1669_1_430 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1669_1_420 ec76064_1669_1_9) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_809 L B ec76064_1669_1_9 (ec76064_1669_1_430 L) ec76064_1669_1_195 (ec76064_1669_1_963 L B)

omit [Fintype I] in
theorem ec76064_1669_1_970 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1759199644876800) ec76064_1669_1_420 (ec76064_1669_1_804 L B)) (ec76064_1669_1_430 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1669_1_420 ec76064_1669_1_9) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_806 L B ec76064_1669_1_9 (ec76064_1669_1_430 L) ec76064_1669_1_195 (ec76064_1669_1_963 L B)

omit [Fintype I] in
theorem ec76064_1669_1_971 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_1669_1_296) (Nat.mul (nat_lit 1) ec76064_1669_1_461) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_815 L B ec76064_1669_1_296 ec76064_1669_1_461 (nat_lit 1) (ec76064_1669_1_961 L B)

omit [Fintype I] in
theorem ec76064_1669_1_972 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_1669_1_296)) (Nat.mul (nat_lit 100) ec76064_1669_1_462) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_818 L B ec76064_1669_1_296 ec76064_1669_1_462 (nat_lit 100) (ec76064_1669_1_962 L B)

omit [Fintype I] in
theorem ec76064_1669_1_975 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) ec76064_1669_1_104 ec76064_1669_1_438 → @LT.lt.{0} Real Real.instLT ec76064_1669_1_313 ec76064_1669_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_468 ec76064_1669_1_438) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_816 L B ec76064_1669_1_313 ec76064_1669_1_104 ec76064_1669_1_468 ec76064_1669_1_438 (ec76064_1669_1_972 L B)

omit [Fintype I] in
theorem ec76064_1669_1_976 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_380 L) ec76064_1669_1_472 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_430 L) (ec76064_1669_1_380 L)) (Nat.add ec76064_1669_1_442 ec76064_1669_1_472) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_811 L B (ec76064_1669_1_430 L) (ec76064_1669_1_380 L) ec76064_1669_1_442 ec76064_1669_1_472 (ec76064_1669_1_970 L B)

omit [Fintype I] in
theorem ec76064_1669_1_977 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (ec76064_1669_1_448 L) ec76064_1669_1_483 → @Eq.{1} Real (ec76064_1669_1_430 L) (ec76064_1669_1_448 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_437 ec76064_1669_1_483) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_817 L B (ec76064_1669_1_430 L) (ec76064_1669_1_448 L) ec76064_1669_1_437 ec76064_1669_1_483 (ec76064_1669_1_969 L B)

omit [Fintype I] in
theorem ec76064_1669_1_978 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_380 L) (ec76064_1669_1_272 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_467 ec76064_1669_1_623) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_964 L B (ec76064_1669_1_806 L B ec76064_1669_1_416 (ec76064_1669_1_272 L) (ec76064_1669_1_803 L B) (ec76064_1669_1_808 L B))

omit [Fintype I] in
theorem ec76064_1669_1_979 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec76064_1669_1_52) (Nat.mul (nat_lit 70) ec76064_1669_1_426) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_821 L B (nat_lit 70) (ec76064_1669_1_973 L B)

omit [Fintype I] in
theorem ec76064_1669_1_982 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_467 ec76064_1669_1_623) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_978 L B (ec76064_1669_1_278 L ec76064_1669_1_109 ec76064_1669_1_52 (ec76064_1669_1_380 L) (ec76064_1669_1_272 L) (ec76064_1669_1_391 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_1669_1_368 L) (ec76064_1669_1_272 L) (ec76064_1669_1_368 L) (ec76064_1669_1_275 L ec76064_1669_1_52 (ec76064_1669_1_368 L) ec76064_1669_1_52 (ec76064_1669_1_368 L) (ec76064_1669_1_284 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec76064_1669_1_52) (ec76064_1669_1_374 L)) (ec76064_1669_1_284 L)) ec76064_1669_1_317)

omit [Fintype I] in
theorem ec76064_1669_1_983 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add (nat_lit 0) ec76064_1669_1_426) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_816 L B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1669_1_52 (nat_lit 0) ec76064_1669_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_1669_1_810 L B)) (ec76064_1669_1_973 L B)

omit [Fintype I] in
theorem ec76064_1669_1_984 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add (nat_lit 0) ec76064_1669_1_426) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_983 L B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_1669_1_986 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_691) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_691 Bool.false (nat_lit 13107199) (ec76064_1669_1_982 L B)

omit [Fintype I] in
theorem ec76064_1669_1_987 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 439799530127359)) ec76064_1669_1_443) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_443 Bool.true (nat_lit 439799530127359) (ec76064_1669_1_984 L B)

omit [Fintype I] in
theorem ec76064_1669_1_988 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_735 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_693 ec76064_1669_1_735) (Bool.or Bool.false Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_693 ec76064_1669_1_735 Bool.false Bool.true (ec76064_1669_1_986 L B)

omit [Fintype I] in
theorem ec76064_1669_1_989 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_631 L) (ec76064_1669_1_638 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_579 ec76064_1669_1_576) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_901 L B (ec76064_1669_1_903 L B)

omit [Fintype I] in
theorem ec76064_1669_1_990 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_579 ec76064_1669_1_576) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_989 L B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec76064_1669_1_629 L) (ec76064_1669_1_632 L) (ec76064_1669_1_593 L))

omit [Fintype I] in
theorem ec76064_1669_1_991 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_58 L) ec76064_1669_1_312) (Nat.add ec76064_1669_1_621 ec76064_1669_1_471) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_811 L B (ec76064_1669_1_58 L) ec76064_1669_1_312 ec76064_1669_1_621 ec76064_1669_1_471 (ec76064_1669_1_838 L B) (ec76064_1669_1_971 L B)

omit [Fintype I] in
theorem ec76064_1669_1_992 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_690) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_690 Bool.false (nat_lit 13107199) (ec76064_1669_1_990 L B)

omit [Fintype I] in
theorem ec76064_1669_1_993 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_687 ec76064_1669_1_708) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_879 L B (ec76064_1669_1_937 L B hB)

omit [Fintype I] in
theorem ec76064_1669_1_994 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) ec76064_1669_1_790 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_767 L B) (Nat.add ec76064_1669_1_754 ec76064_1669_1_790) (Bool.or Bool.false Bool.true) :=
  fun (L : Nat) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1669_1_770 L B ec76064_1669_1_754 ec76064_1669_1_790 Bool.false Bool.true (ec76064_1669_1_993 L B hB)

omit [Fintype I] in
theorem ec76064_1669_1_995 :
    ∀ (L : Nat) (B : Real), @LE.le.{0} Real Real.instLE (ec76064_1669_1_272 L) (ec76064_1669_1_361 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_625 ec76064_1669_1_686) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_814 L B (ec76064_1669_1_272 L) (ec76064_1669_1_361 L) ec76064_1669_1_625 ec76064_1669_1_686 (ec76064_1669_1_809 L B ec76064_1669_1_416 (ec76064_1669_1_272 L) (ec76064_1669_1_803 L B) (ec76064_1669_1_808 L B)) (ec76064_1669_1_991 L B)

omit [Fintype I] in
theorem ec76064_1669_1_996 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_705 ec76064_1669_1_714) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_940 L B (ec76064_1669_1_895 L B)

omit [Fintype I] in
theorem ec76064_1669_1_997 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT (ec76064_1669_1_297 B) (ec76064_1669_1_631 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_495 ec76064_1669_1_578) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_941 L B (ec76064_1669_1_898 L B)

omit [Fintype I] in
theorem ec76064_1669_1_998 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_289 B) (ec76064_1669_1_49 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_575 ec76064_1669_1_550) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_922 L B (ec76064_1669_1_917 L B)

omit [Fintype I] in
theorem ec76064_1669_1_999 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_575 ec76064_1669_1_550) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_998 L B (ec76064_1669_1_204 B)

omit [Fintype I] in
theorem ec76064_1669_1_1000 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 4915199)) ec76064_1669_1_678) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_678 Bool.false (nat_lit 4915199) (ec76064_1669_1_999 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1001 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_700 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_683 ec76064_1669_1_700) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_683 ec76064_1669_1_700 Bool.false Bool.false (ec76064_1669_1_1000 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1002 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_297 B) (ec76064_1669_1_271 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_524 ec76064_1669_1_493) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_933 L B (ec76064_1669_1_934 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1003 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_524 ec76064_1669_1_493) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1002 L B (ec76064_1669_1_281 B).2

omit [Fintype I] in
theorem ec76064_1669_1_1004 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_671) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_671 Bool.false (nat_lit 13107199) (ec76064_1669_1_1003 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1006 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_694 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_674 ec76064_1669_1_694) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_674 ec76064_1669_1_694 Bool.false Bool.false (ec76064_1669_1_1004 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1016 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_430 L) (ec76064_1669_1_448 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_437 ec76064_1669_1_483) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_977 L B (ec76064_1669_1_952 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1017 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_437 ec76064_1669_1_483) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1016 L B (ec76064_1669_1_278 L (ec76064_1669_1_257 L) (ec76064_1669_1_283 L) (ec76064_1669_1_430 L) (ec76064_1669_1_448 L) (ec76064_1669_1_435 L) (ec76064_1669_1_463 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec76064_1669_1_32 L))

omit [Fintype I] in
theorem ec76064_1669_1_1018 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1669_1_810 L B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_430 L) (ec76064_1669_1_380 L)) (Nat.add ec76064_1669_1_442 ec76064_1669_1_472) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_976 L B (ec76064_1669_1_954 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1019 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_656) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_656 Bool.false (nat_lit 13107199) (ec76064_1669_1_1017 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1020 :
    ∀ (L : Nat) (B : Real), @LT.lt.{0} Real Real.instLT ec76064_1669_1_313 ec76064_1669_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_468 ec76064_1669_1_438) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_975 L B (ec76064_1669_1_979 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1021 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_468 ec76064_1669_1_438) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1020 L B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit [Fintype I] in
theorem ec76064_1669_1_1022 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 131071)) ec76064_1669_1_648) Bool.true :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_648 Bool.true (nat_lit 131071) (ec76064_1669_1_1021 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1023 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_466 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_661 ec76064_1669_1_466) (Bool.or Bool.true Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_661 ec76064_1669_1_466 Bool.true Bool.true (ec76064_1669_1_1022 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1024 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_706 ec76064_1669_1_756) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_939 L B (ec76064_1669_1_996 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1025 :
    ∀ (L : Nat) (B : Real), @Eq.{1} Real (ec76064_1669_1_499 L) (ec76064_1669_1_622 L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_595 ec76064_1669_1_647) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_848 L B (ec76064_1669_1_1018 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1026 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_595 ec76064_1669_1_647) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1025 L B (ec76064_1669_1_278 L (ec76064_1669_1_346 L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1669_1_257 L) ec76064_1669_1_109) (ec76064_1669_1_499 L) (ec76064_1669_1_622 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec76064_1669_1_330 L (ec76064_1669_1_346 L)) (ec76064_1669_1_499 L) (ec76064_1669_1_586 L) (ec76064_1669_1_275 L (ec76064_1669_1_346 L) (ec76064_1669_1_368 L) (ec76064_1669_1_429 L) (ec76064_1669_1_586 L) (ec76064_1669_1_284 L) (ec76064_1669_1_351 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec76064_1669_1_346 L) (ec76064_1669_1_368 L) ec76064_1669_1_52 (ec76064_1669_1_368 L) (ec76064_1669_1_374 L))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec76064_1669_1_346 L) (ec76064_1669_1_272 L) (ec76064_1669_1_429 L) (ec76064_1669_1_368 L) (ec76064_1669_1_586 L) (ec76064_1669_1_351 L) (ec76064_1669_1_284 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec76064_1669_1_346 L) ec76064_1669_1_52 (ec76064_1669_1_368 L) (ec76064_1669_1_368 L) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec76064_1669_1_368 L))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec76064_1669_1_272 L) (ec76064_1669_1_257 L) ec76064_1669_1_109 (ec76064_1669_1_430 L) (ec76064_1669_1_380 L) (ec76064_1669_1_435 L) (ec76064_1669_1_391 L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec76064_1669_1_240 L) ec76064_1669_1_50))

omit [Fintype I] in
theorem ec76064_1669_1_1027 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ (nat_lit 13107199)) ec76064_1669_1_722) Bool.false :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B ec76064_1669_1_722 Bool.false (nat_lit 13107199) (ec76064_1669_1_1026 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1028 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_664 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_723 ec76064_1669_1_664) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_723 ec76064_1669_1_664 Bool.false Bool.false (ec76064_1669_1_1027 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1029 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_683 ec76064_1669_1_700) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1001 L B (ec76064_1669_1_965 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1030 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_751 ec76064_1669_1_786) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_751 ec76064_1669_1_786 Bool.false Bool.false (ec76064_1669_1_1029 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1038 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_674 ec76064_1669_1_694) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1006 L B (ec76064_1669_1_992 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1039 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_661 ec76064_1669_1_466) (Bool.or Bool.true Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1023 L B (ec76064_1669_1_987 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1040 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_741 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_704 ec76064_1669_1_741) (Bool.or Bool.true Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_704 ec76064_1669_1_741 Bool.true Bool.false (ec76064_1669_1_1039 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1041 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_723 ec76064_1669_1_664) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1028 L B (ec76064_1669_1_1019 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1042 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_777 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_752 ec76064_1669_1_777) (Bool.or Bool.false Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_752 ec76064_1669_1_777 Bool.false Bool.true (ec76064_1669_1_1041 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1043 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_751 ec76064_1669_1_786) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1030 L B (ec76064_1669_1_1024 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1044 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_704 ec76064_1669_1_741) (Bool.or Bool.true Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1040 L B (ec76064_1669_1_1038 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1045 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_781 ec76064_1669_1_797) (Bool.or Bool.true Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_781 ec76064_1669_1_797 Bool.true Bool.false (ec76064_1669_1_1044 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1046 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_781 ec76064_1669_1_797) (Bool.or Bool.true Bool.false) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_1045 L B (ec76064_1669_1_1043 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1047 :
    ∀ (L : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) ec76064_1669_1_825 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add ec76064_1669_1_820 ec76064_1669_1_825) (Bool.or Bool.true Bool.true) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B ec76064_1669_1_820 ec76064_1669_1_825 Bool.true Bool.true (ec76064_1669_1_1046 L B)

omit [Fintype I] in
theorem ec76064_1669_1_1049 :
    ∀ (L : Nat) (B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_812 L B

omit [Fintype I] in
theorem ec76064_1669_1_1050 :
    ∀ (L : Nat) (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1669_1_810 L B) (Nat.mul (Nat.succ n) k) s :=
  fun (L : Nat) (B : Real) ↦ ec76064_1669_1_813 L B

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125

omit [Fintype I] in
theorem ec76064_2162_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
theorem ec76064_2162_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_169 :
    Nat :=
  ec76064_2162_1_149 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 s ec76064_2162_1_125 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_181 :
    Nat :=
  ec76064_2162_1_158 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_189 :
    Nat :=
  ec76064_2162_1_157 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_196 :
    Nat :=
  ec76064_2162_1_144 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_197 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_125 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_125 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
theorem ec76064_2162_1_202 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_125) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec76064_2162_1_125 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_125 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_206 :
    Nat :=
  ec76064_2162_1_153 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_208 :
    Nat :=
  ec76064_2162_1_146 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_217 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_223 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_233 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_235 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_240 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_212

omit [Fintype I] in
theorem ec76064_2162_1_253 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_163) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec76064_2162_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_255 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_196

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_257 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_2162_1_206

omit [Fintype I] in
theorem ec76064_2162_1_259 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_178) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec76064_2162_1_178

omit [Fintype I] in
theorem ec76064_2162_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_163) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec76064_2162_1_163

omit [Fintype I] in
theorem ec76064_2162_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_163), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 s ec76064_2162_1_163 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec76064_2162_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_266 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_2162_1_169

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_268 :
    Nat :=
  ec76064_2162_1_223 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_270 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_179) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec76064_2162_1_179

omit [Fintype I] in
theorem ec76064_2162_1_271 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_212), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 s ec76064_2162_1_212 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_272 :
    Nat :=
  ec76064_2162_1_224 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_273 :
    Nat :=
  ec76064_2162_1_153 ec76064_2162_1_8

omit [Fintype I] in
theorem ec76064_2162_1_277 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_179) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec76064_2162_1_179 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec76064_2162_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_278 :
    Nat :=
  ec76064_2162_1_233 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_279 :
    Nat :=
  ec76064_2162_1_230 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_283 :
    Nat :=
  ec76064_2162_1_144 ec76064_2162_1_74

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_285 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_169

omit [Fintype I] in
theorem ec76064_2162_1_287 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_179) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec76064_2162_1_179 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec76064_2162_1_179

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_288 :
    Nat :=
  ec76064_2162_1_156 ec76064_2162_1_8

omit [Fintype I] in
theorem ec76064_2162_1_295 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_179) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec76064_2162_1_179

omit [Fintype I] in
theorem ec76064_2162_1_300 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_212) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
theorem ec76064_2162_1_303 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_178) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec76064_2162_1_178

omit [Fintype I] in
theorem ec76064_2162_1_307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_212) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
theorem ec76064_2162_1_308 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_178) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec76064_2162_1_178 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec76064_2162_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_309 :
    Nat :=
  ec76064_2162_1_240 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_310 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec76064_2162_1_179), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec76064_2162_1_179 s ec76064_2162_1_179 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec76064_2162_1_179

omit [Fintype I] in
theorem ec76064_2162_1_311 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_178) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec76064_2162_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_312 :
    Nat :=
  ec76064_2162_1_149 ec76064_2162_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_313 :
    Nat :=
  ec76064_2162_1_158 ec76064_2162_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_315 :
    Nat :=
  ec76064_2162_1_217 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_317 :
    Nat :=
  ec76064_2162_1_235 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_319 :
    Nat :=
  ec76064_2162_1_146 ec76064_2162_1_7

omit [Fintype I] in
theorem ec76064_2162_1_321 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_212) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_212 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
theorem ec76064_2162_1_322 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_163) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5776) ec76064_2162_1_163 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec76064_2162_1_163

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_323 :
    Nat :=
  ec76064_2162_1_249 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_326 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_2162_1_189

omit [Fintype I] in
theorem ec76064_2162_1_329 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec76064_2162_1_163) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec76064_2162_1_163

omit [Fintype I] in
theorem ec76064_2162_1_330 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec76064_2162_1_212) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec76064_2162_1_212 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec76064_2162_1_212

omit [Fintype I] in
theorem ec76064_2162_1_331 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_2162_1_178), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 s ec76064_2162_1_178 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec76064_2162_1_178

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_333 :
    Nat → Nat :=
  Nat.add ec76064_2162_1_323

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_342 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_349 :
    Nat :=
  ec76064_2162_1_240 ec76064_2162_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_356 :
    Nat :=
  ec76064_2162_1_217 ec76064_2162_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_359 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_360 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_312

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_365 :
    Nat :=
  ec76064_2162_1_249 ec76064_2162_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_370 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_273

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_373 :
    Nat :=
  ec76064_2162_1_223 ec76064_2162_1_58

omit [Fintype I] in
theorem ec76064_2162_1_376 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_296) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3236) ec76064_2162_1_296 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_386 :
    Nat :=
  ec76064_2162_1_233 ec76064_2162_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_388 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_2162_1_312

omit [Fintype I] in
theorem ec76064_2162_1_393 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_296), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 s ec76064_2162_1_296 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_395 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_279

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_397 :
    Nat :=
  ec76064_2162_1_235 ec76064_2162_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_399 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_2162_1_323

omit [Fintype I] in
theorem ec76064_2162_1_401 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_296) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_402 :
    Nat :=
  ec76064_2162_1_230 ec76064_2162_1_13

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_404 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_272

omit [Fintype I] in
theorem ec76064_2162_1_405 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_296) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_296 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_406 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_2162_1_313

omit [Fintype I] in
theorem ec76064_2162_1_408 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec76064_2162_1_296) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_296 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec76064_2162_1_296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_416 :
    Nat :=
  ec76064_2162_1_335 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_420 :
    Nat :=
  ec76064_2162_1_342 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_421 :
    Nat :=
  ec76064_2162_1_224 ec76064_2162_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_422 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_2162_1_288

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_424 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_2162_1_268

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_428 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_278

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_433 :
    Nat → Nat :=
  Nat.add ec76064_2162_1_404

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_436 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec76064_2162_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_445 :
    Nat :=
  ec76064_2162_1_235 ec76064_2162_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_449 :
    Nat :=
  ec76064_2162_1_342 ec76064_2162_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_452 :
    Nat :=
  ec76064_2162_1_240 ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_454 :
    Nat :=
  ec76064_2162_1_223 ec76064_2162_1_140

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_461 :
    Nat :=
  ec76064_2162_1_224 ec76064_2162_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_463 :
    Nat :=
  ec76064_2162_1_230 ec76064_2162_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_465 :
    Nat :=
  ec76064_2162_1_233 ec76064_2162_1_119

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_477 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_2162_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_479 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_2162_1_402

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_481 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_2162_1_416

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_482 :
    Nat :=
  Nat.mul (nat_lit 297) ec76064_2162_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_483 :
    Nat :=
  ec76064_2162_1_217 ec76064_2162_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_485 :
    Nat :=
  ec76064_2162_1_249 ec76064_2162_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_486 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_487 :
    Nat :=
  ec76064_2162_1_335 ec76064_2162_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_493 :
    Nat :=
  ec76064_2162_1_84 ec76064_2162_1_370

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_494 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_360

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_496 :
    Nat → Nat :=
  Nat.add ec76064_2162_1_452

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_497 :
    Nat → Nat :=
  Nat.add ec76064_2162_1_486

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_506 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_2162_1_465

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_514 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_449

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_519 :
    Nat :=
  ec76064_2162_1_342 ec76064_2162_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_522 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_525 :
    Nat :=
  ec76064_2162_1_335 ec76064_2162_1_141

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_526 :
    Nat :=
  Nat.mul (nat_lit 297) ec76064_2162_1_449

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_536 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_2162_1_445

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_541 :
    Nat → Nat :=
  Nat.add ec76064_2162_1_522

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_544 :
    Nat → Nat :=
  Nat.add ec76064_2162_1_536

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_557 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_2162_1_525

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_560 :
    Nat :=
  ec76064_2162_1_335 ec76064_2162_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_562 :
    Nat :=
  Nat.add ec76064_2162_1_208 ec76064_2162_1_319

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_577 :
    Nat :=
  ec76064_2162_1_342 ec76064_2162_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_587 :
    Nat :=
  Nat.add ec76064_2162_1_406 ec76064_2162_1_169

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_588 :
    Nat :=
  Nat.add ec76064_2162_1_313 ec76064_2162_1_266

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_591 :
    Nat :=
  Nat.add ec76064_2162_1_181 ec76064_2162_1_388

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_599 :
    Nat :=
  Nat.add ec76064_2162_1_326 ec76064_2162_1_283

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_601 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_577

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_625 :
    Nat :=
  Nat.add ec76064_2162_1_349 ec76064_2162_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_628 :
    Nat :=
  Nat.add ec76064_2162_1_309 ec76064_2162_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_644 :
    Nat :=
  ec76064_2162_1_333 ec76064_2162_1_356

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_646 :
    Nat :=
  Nat.add ec76064_2162_1_422 ec76064_2162_1_257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_647 :
    Nat :=
  Nat.add ec76064_2162_1_356 ec76064_2162_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_654 :
    Nat :=
  ec76064_2162_1_496 ec76064_2162_1_309

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_661 :
    Nat :=
  Nat.add ec76064_2162_1_359 ec76064_2162_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_662 :
    Nat :=
  ec76064_2162_1_333 ec76064_2162_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_664 :
    Nat :=
  Nat.add ec76064_2162_1_317 ec76064_2162_1_454

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_666 :
    Nat :=
  Nat.add ec76064_2162_1_272 ec76064_2162_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_668 :
    Nat :=
  Nat.add ec76064_2162_1_483 ec76064_2162_1_315

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_684 :
    Nat :=
  Nat.add ec76064_2162_1_399 ec76064_2162_1_483

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_686 :
    Nat :=
  ec76064_2162_1_496 ec76064_2162_1_349

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_688 :
    Nat :=
  Nat.add ec76064_2162_1_397 ec76064_2162_1_454

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_692 :
    Nat :=
  Nat.add ec76064_2162_1_420 ec76064_2162_1_487

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_695 :
    Nat :=
  Nat.add ec76064_2162_1_463 ec76064_2162_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_704 :
    Nat :=
  ec76064_2162_1_84 ec76064_2162_1_664

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_715 :
    Nat :=
  ec76064_2162_1_544 ec76064_2162_1_424

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_722 :
    Nat :=
  Nat.add ec76064_2162_1_395 ec76064_2162_1_506

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_736 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_692

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_737 :
    Nat :=
  ec76064_2162_1_84 ec76064_2162_1_688

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_738 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_695

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_746 :
    Nat :=
  Nat.add ec76064_2162_1_526 ec76064_2162_1_481

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_753 :
    Nat :=
  ec76064_2162_1_544 ec76064_2162_1_477

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_771 :
    Nat :=
  Nat.add ec76064_2162_1_482 ec76064_2162_1_557

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_772 :
    Nat :=
  Nat.add ec76064_2162_1_449 ec76064_2162_1_560

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_773 :
    Nat :=
  Nat.add ec76064_2162_1_601 ec76064_2162_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_776 :
    Nat :=
  Nat.add ec76064_2162_1_514 ec76064_2162_1_519

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_799 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_772

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_804 :
    Nat :=
  Nat.add ec76064_2162_1_654 ec76064_2162_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_806 :
    Nat :=
  Nat.add ec76064_2162_1_485 ec76064_2162_1_647

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_812 :
    Nat :=
  Nat.add ec76064_2162_1_625 ec76064_2162_1_461

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_821 :
    Nat :=
  Nat.add ec76064_2162_1_365 ec76064_2162_1_668

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_823 :
    Nat :=
  Nat.add ec76064_2162_1_686 ec76064_2162_1_272

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_845 :
    Nat :=
  Nat.add ec76064_2162_1_661 ec76064_2162_1_461

omit [Fintype I] in
theorem ec76064_2162_1_855 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 ec76064_2162_1_178 ec76064_2162_1_743 :=
  ec76064_2162_1_331 ec76064_2162_1_743

omit [Fintype I] in
theorem ec76064_2162_1_877 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 ec76064_2162_1_178 ec76064_2162_1_766 :=
  ec76064_2162_1_331 ec76064_2162_1_766

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_958 :
    Nat :=
  ec76064_2162_1_433 ec76064_2162_1_804

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_984 :
    Nat :=
  ec76064_2162_1_433 ec76064_2162_1_812

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_996 :
    Nat :=
  Nat.add ec76064_2162_1_773 ec76064_2162_1_525

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1012 :
    Nat :=
  ec76064_2162_1_497 ec76064_2162_1_823

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1016 :
    Nat :=
  Nat.add ec76064_2162_1_776 ec76064_2162_1_560

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1028 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_996

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1039 :
    Nat :=
  ec76064_2162_1_497 ec76064_2162_1_845

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1045 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1016

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1111 :
    Nat :=
  Nat.add ec76064_2162_1_722 ec76064_2162_1_738

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1319 :
    Nat :=
  Nat.add ec76064_2162_1_746 ec76064_2162_1_1028

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1334 :
    Nat :=
  Nat.add ec76064_2162_1_771 ec76064_2162_1_1045

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_SlotEnergy
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharpened slot energy estimate

For implicit coordinate changes we need nonlinearity (terms from lower slots)
to strictly lower a shifted energy, thus paying for its coefficients.
For the polynomial equation the key is the allowance profile
`max (2i−1) 0`, which remains superadditive and nondecreasing if we lower
any one positive-index value by 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt WittDifferential

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}


/-- A level of polynomial evaluation, after removing the symbol part. -/
theorem slot_residual [Fintype σ] [CharP R p] (H : EnergyFiltration R)
    (φ : A →+* W p s R) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (f : MvPolynomial σ A) (D : ℝ) (hd : f.totalDegree ≤ D)
    (j : Fin s) (hj : 0 < j.val) (M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (x : σ → W p s R)
    (hx : ∀ i k, k < j → H.has ((b + M * shiftRate k.val) * p ^ k.val) ((x i).slot k)) :
    H.has ((D*b + M * (shiftRate j.val - 1)) * p ^ j.val)
      ((eval₂Hom φ x f).slot j -
        ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j) := by
  rw [← symbol_cut φ j hj x f]
  let a := capped j.val M hM hj
  have hx' (i) : (H.witt a).has b (cut j (x i)) := by
    intro k
    change H.has ((b + M * ((2 * k.val - (if k.val = j.val then 2 else 1) : ℕ) : ℝ)) * _)
      (if _ then _ else _)
    split
    next he =>
      rw [ite_eq_right (by omega)]; exact H.zero
    next =>
      split
      next hkj => exact hx i k hkj
      · exact H.zero
  have hc' (c) : (H.witt a).has 0 (φ c) := by
    intro i; exact H.weaken (hc _ _) (by have := a.nonneg i.val; positivity)
  have hr : shiftRate j.val - 1 = ((2*j.val - 2 : ℕ) : ℝ) := by
    unfold shiftRate
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show 2*j.val-1 = 2*j.val-2+1 by omega))
  rw [hr, show M * ((2*j.val - 2 : ℕ) : ℝ) = a.val j.val by simp [a, capped]]
  exact (H.witt a).eval₂_of_degree φ hc' hb hx' hd j

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ImplicitCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_cell _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.N_mul_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.cell_coords_N _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_hi _root_.OAI.NumberTheory.ABC.Decoder.NormalForm.slot_lo _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.WDeg.zero _root_.OAI.NumberTheory.ABC.Witt.WEnergy.zero _root_.OAI.NumberTheory.ABC.Witt.WHomog.zero _root_.OAI.NumberTheory.ABC.Witt.WLow.zero _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.constantCoeff_shift _root_.OAI.NumberTheory.ABC.Witt.expandW_C _root_.OAI.NumberTheory.ABC.Witt.expandW_X _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.map_shift_wx _root_.OAI.NumberTheory.ABC.Witt.map_waeval_wx _root_.OAI.NumberTheory.ABC.Witt.shift_C _root_.OAI.NumberTheory.ABC.Witt.shift_neg_shift _root_.OAI.NumberTheory.ABC.Witt.shift_shift_neg _root_.OAI.NumberTheory.ABC.Witt.shift_zero _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.ABC.Witt.waeval_C _root_.OAI.NumberTheory.ABC.Witt.waeval_X _root_.OAI.NumberTheory.ABC.Witt.waeval_zero _root_.OAI.NumberTheory.ABC.Witt.waeval_zero' _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the implicit transition lemma

Residual estimate applied to defining equations gives slot bounds inductively
and then strict bounds upon removing the leading linear action. Absorbing the
linear action (split into elementary matrices) yields the path.

See also the two modules for the estimates and moves separately.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

/-! ## Linear combination of the residuals -/


variable {I J A R P C₀ : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] [CommRing C₀] {p m : ℕ} [Fact p.Prime]
    [CharP P p]

section

/-! Here B,L,d live in P rather than R. -/

lemma residuals
    (H : EnergyFiltration P)
    (φ : C₀ →+* W p (m+1) P) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (b : ℝ) (hb : 1 ≤ b)
    (F : A → MvPolynomial J C₀) (hd : ∀ a, (F a).totalDegree ≤ b)
    (x : I → J) (z : J → W p (m+1) P) (he : ∀ a, eval₂Hom φ z (F a) = 0)
    (hz : ∀ j, H.has b (W.base (z j)))
    (hx : ∀ i (n : Fin m),
      H.has (price p (moveCost b) (i, n)) ((z (x i)).slot n.succ))
    (B : J → I → P) (hB : ∀ j i, H.has b (B j i))
    (L : J → A → P) (hL : ∀ j a, H.has b (L j a))
    (heq : ∀ j t, (∑ a, L j a * W.base (eval₂Hom φ z (pderiv t (F a)))) =
      (if t = j then (1 : P) else 0) - ∑ i, if t = x i then B j i else 0) :
    ∀ (l : Fin (m+1)),
      let q := (p : ℝ) ^ l.val
      let w := moveCost b * shiftRate l.val
      let Fr := iterateFrobenius P p l.val
      (∀ j, H.has ((b+w)*q) ((z j).slot l)) ∧
      (0 < l.val → ∀ j, H.has ((w - 3*b)*q)
        ((z j).slot l - ∑ i, Fr (B j i) * (z (x i)).slot l)) := by
  have hb0 : 0 ≤ b := by linarith
  have hmc : 0 ≤ moveCost b := by unfold moveCost; positivity
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro q w Fr
    by_cases h : l = 0
    · subst l
      simpa [q, w, shiftRate, W.base_apply] using hz
    have hl : 0 < l.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    let sym (j) := ∑ i, Fr (B j i) * (z (x i)).slot l
    have err (j) : H.has ((w - 3*b)*q) ((z j).slot l - sym j) := by
      unfold sym
      rw [combine Fr j x (fun t => (z t).slot l) (B j) (L j)
        (fun a t => W.base (eval₂Hom φ z (pderiv t (F a)))) (heq j)]
      refine H.sum fun a _ => ?_
      have r := slot_residual H φ hc (F a) b (hd a) l hl (moveCost b) b hmc hb0 z
        (fun i n hn => (ih n hn).1 i)
      rw [he, W.slot_zero, zero_sub] at r
      have r' := H.neg r
      rw [neg_neg] at r'
      refine H.weaken (H.mul (H.pow (hL j a) (p ^ l.val)) r') ?_
      dsimp [w, q, moveCost]
      push_cast
      exact le_of_eq (by ring)
    refine ⟨fun j => ?_, fun _ => err⟩
    rw [← sub_add_cancel ((z j).slot l) (sym j)]
    refine H.add (H.weaken (err j) ?_) (H.sum fun i _ => ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by unfold q; positivity)
    · obtain ⟨n, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      refine H.weaken (H.mul (H.pow (hB j i) (p ^ n.succ.val)) (hx i n)) ?_
      have sh : shiftRate (n.val + 1) = 2*(n.val : ℝ)+1 := by
        unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val + 1 by omega)
      dsimp [w, q, price]
      rw [sh]
      push_cast
      exact le_of_eq (by ring)

end

end OAI.NumberTheory.Vojta.Geometry.Jacobian

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt

theorem implicitWittTransition : ImplicitWittTransition := by
  intro I J A _ _ _ _ _ p m _ k R _ _ _ _
    S b hb F hd c hc x y z he hz hx B hB L hL hid g hg M hM N hmn hN ls hls hl D
  let P := PosPoly I m R
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  let ι : R →+* P := C
  let φ : W p (m+1) k →+* W p (m+1) P := W.map (ι.comp (algebraMap k R))
  let evalBase := eval₂Hom ((algebraMap k R).comp W.base) c
    (σ := J) (R := W p (m+1) k)
  have heval (f) : W.base (eval₂Hom φ z f) = ι (evalBase f) := by
    suffices W.base.comp (eval₂Hom φ z) = ι.comp evalBase from DFunLike.congr_fun this f
    apply MvPolynomial.ringHom_ext
    · intro; simp [evalBase, φ, W.base_apply]
    · intro; simp [evalBase, hz]; rfl

  have step := residuals H φ
    (fun _ _ => (costFil k S).poly_C _ (algebraMap_mem_cost le_rfl _))
    b hb F hd x z he
    (fun j => by rw [hz]; exact (costFil k S).poly_C _ (hc j))
    (fun i n => by rw [hx]; exact (costFil k S).poly_X _ _)
    (fun j i => ι (B j i)) (fun j i => (costFil k S).poly_C _ (hB j i))
    (fun j a => ι (L j a)) (fun j a => (costFil k S).poly_C _ (hL j a))
    (fun j t => by
      simp only [heval, ← map_mul, ← map_sum]
      dsimp only [evalBase]
      rw [hid]; simp [apply_ite])
  refine undo S b hb D M ls hls hl N hmn hN _ ?_
  intro i n
  have e := (step n.succ).2 (Nat.zero_lt_succ _) (y i)
  simp only [hx] at e
  have emix : mix p M X (i, n) =
      ι (g i ^ (p ^ (n.val+1))) *
        ∑ j, iterateFrobenius P p n.succ.val (ι (B (y i) j)) * X (j, n) := by
    simp only [mix, hM, map_mul, mul_assoc]
    refine Eq.trans ?_ (Finset.mul_sum ..).symm
    simp [iterateFrobenius_def, ι]
  rw [emix]
  change H.has _ (ι (g i ^ (p ^ (n.val+1))) * _ - ι _ * _)
  rw [← mul_sub]
  refine H.weaken (H.mul ((costFil k S).poly_C _ (pow_mem_cost (hg i) (p ^ (n.val+1)))) e) ?_
  have sh : shiftRate (n.val+1) = 2*(n.val : ℝ)+1 := by
    unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val+1 by omega)
  simp only [price, Fin.val_succ, sh, Nat.cast_pow]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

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

theorem ec97860_1489_1_629 :
    ∀ (n c : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec97860_1489_1_340 n c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_1489_1_340 n c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (n c : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec97860_1489_1_340 n c)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_1489_1_340 n c) (ec97860_1489_1_346 n c))

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec48127_5092_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_74

omit g in
@[reducible] noncomputable def ec48127_5092_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_64

omit g in
@[reducible] noncomputable def ec48127_5092_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_64

omit g in
@[reducible] noncomputable def ec48127_5092_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_53

omit g in
@[reducible] noncomputable def ec48127_5092_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_53

omit g in
@[reducible] noncomputable def ec48127_5092_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_74

omit g in
@[reducible] noncomputable def ec48127_5092_1_97 :
    Nat :=
  ec48127_5092_1_83 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_105 :
    Nat :=
  ec48127_5092_1_94 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_109 :
    Nat :=
  ec48127_5092_1_89 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_110 :
    Nat :=
  ec48127_5092_1_85 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_117 :
    Nat :=
  ec48127_5092_1_82 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_118 :
    Nat :=
  ec48127_5092_1_86 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_102

omit g in
@[reducible] noncomputable def ec48127_5092_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_103

omit g in
@[reducible] noncomputable def ec48127_5092_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_103

omit g in
@[reducible] noncomputable def ec48127_5092_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_99

omit g in
@[reducible] noncomputable def ec48127_5092_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_99

omit g in
@[reducible] noncomputable def ec48127_5092_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_122

omit g in
@[reducible] noncomputable def ec48127_5092_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_102

omit g in
@[reducible] noncomputable def ec48127_5092_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_122

omit g in
@[reducible] noncomputable def ec48127_5092_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_108

omit g in
@[reducible] noncomputable def ec48127_5092_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_108

omit g in
@[reducible] noncomputable def ec48127_5092_1_162 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_5092_1_105

omit g in
@[reducible] noncomputable def ec48127_5092_1_169 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_5092_1_110

omit g in
@[reducible] noncomputable def ec48127_5092_1_171 :
    Nat :=
  ec48127_5092_1_152 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_174 :
    Nat :=
  ec48127_5092_1_128 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_176 :
    Nat :=
  ec48127_5092_1_147 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_177 :
    Nat :=
  ec48127_5092_1_156 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_187 :
    Nat :=
  ec48127_5092_1_141 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_188 :
    Nat :=
  ec48127_5092_1_83 ec48127_5092_1_32

omit g in
@[reducible] noncomputable def ec48127_5092_1_189 :
    Nat :=
  ec48127_5092_1_159 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_190 :
    Nat :=
  ec48127_5092_1_132 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_192 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_109

omit g in
@[reducible] noncomputable def ec48127_5092_1_193 :
    Nat :=
  Nat.mul (nat_lit 1954304) ec48127_5092_1_118

omit g in
@[reducible] noncomputable def ec48127_5092_1_194 :
    Nat :=
  ec48127_5092_1_149 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_195 :
    Nat :=
  ec48127_5092_1_82 ec48127_5092_1_4

omit g in
@[reducible] noncomputable def ec48127_5092_1_196 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_117

omit g in
@[reducible] noncomputable def ec48127_5092_1_197 :
    Nat :=
  ec48127_5092_1_129 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_204 :
    Nat :=
  ec48127_5092_1_137 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_208 :
    Nat :=
  ec48127_5092_1_85 ec48127_5092_1_32

omit g in
@[reducible] noncomputable def ec48127_5092_1_209 :
    Nat :=
  ec48127_5092_1_89 ec48127_5092_1_8

omit g in
@[reducible] noncomputable def ec48127_5092_1_215 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_183

omit g in
@[reducible] noncomputable def ec48127_5092_1_217 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_170

omit g in
@[reducible] noncomputable def ec48127_5092_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_183

omit g in
@[reducible] noncomputable def ec48127_5092_1_219 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_179

omit g in
@[reducible] noncomputable def ec48127_5092_1_220 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_170

omit g in
@[reducible] noncomputable def ec48127_5092_1_221 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_179

omit g in
@[reducible] noncomputable def ec48127_5092_1_223 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_5092_1_197

omit g in
@[reducible] noncomputable def ec48127_5092_1_226 :
    Nat :=
  ec48127_5092_1_219 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_227 :
    Nat :=
  ec48127_5092_1_221 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_228 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_5092_1_204

omit g in
@[reducible] noncomputable def ec48127_5092_1_229 :
    Nat :=
  ec48127_5092_1_141 ec48127_5092_1_18

omit g in
@[reducible] noncomputable def ec48127_5092_1_234 :
    Nat :=
  ec48127_5092_1_149 ec48127_5092_1_25

omit g in
@[reducible] noncomputable def ec48127_5092_1_244 :
    Nat :=
  ec48127_5092_1_129 ec48127_5092_1_27

omit g in
@[reducible] noncomputable def ec48127_5092_1_245 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_5092_1_188

omit g in
@[reducible] noncomputable def ec48127_5092_1_250 :
    Nat :=
  ec48127_5092_1_128 ec48127_5092_1_25

omit g in
@[reducible] noncomputable def ec48127_5092_1_251 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_5092_1_190

omit g in
@[reducible] noncomputable def ec48127_5092_1_256 :
    Nat :=
  ec48127_5092_1_218 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_259 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_194

omit g in
@[reducible] noncomputable def ec48127_5092_1_269 :
    Nat :=
  ec48127_5092_1_217 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_273 :
    Nat :=
  ec48127_5092_1_220 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_276 :
    Nat :=
  ec48127_5092_1_215 (nat_lit 1)

omit g in
theorem ec48127_5092_1_283 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (Real.exp K)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1)

omit g in
@[reducible] noncomputable def ec48127_5092_1_288 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec48127_5092_1_196

omit g in
@[reducible] noncomputable def ec48127_5092_1_289 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1954302)) ec48127_5092_1_192

omit g in
@[reducible] noncomputable def ec48127_5092_1_292 :
    Nat :=
  ec48127_5092_1_217 ec48127_5092_1_7

omit g in
@[reducible] noncomputable def ec48127_5092_1_294 :
    Nat :=
  ec48127_5092_1_219 ec48127_5092_1_13

omit g in
@[reducible] noncomputable def ec48127_5092_1_298 :
    Nat :=
  ec48127_5092_1_215 ec48127_5092_1_11

omit g in
@[reducible] noncomputable def ec48127_5092_1_300 :
    Nat :=
  ec48127_5092_1_129 ec48127_5092_1_79

omit g in
@[reducible] noncomputable def ec48127_5092_1_305 :
    Nat :=
  Nat.mul (nat_lit 7) ec48127_5092_1_227

omit g in
@[reducible] noncomputable def ec48127_5092_1_306 :
    Nat :=
  ec48127_5092_1_221 ec48127_5092_1_13

omit g in
@[reducible] noncomputable def ec48127_5092_1_310 :
    Nat :=
  ec48127_5092_1_220 ec48127_5092_1_7

omit g in
@[reducible] noncomputable def ec48127_5092_1_311 :
    Nat :=
  ec48127_5092_1_149 ec48127_5092_1_69

omit g in
@[reducible] noncomputable def ec48127_5092_1_312 :
    Nat :=
  Nat.mul (nat_lit 69) ec48127_5092_1_276

omit g in
@[reducible] noncomputable def ec48127_5092_1_316 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_227

omit g in
@[reducible] noncomputable def ec48127_5092_1_317 :
    Nat :=
  Nat.mul (nat_lit 5865) ec48127_5092_1_269

omit g in
@[reducible] noncomputable def ec48127_5092_1_318 :
    Nat :=
  ec48127_5092_1_132 ec48127_5092_1_79

omit g in
@[reducible] noncomputable def ec48127_5092_1_320 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_5092_1_234

omit g in
@[reducible] noncomputable def ec48127_5092_1_321 :
    Nat :=
  ec48127_5092_1_218 ec48127_5092_1_11

omit g in
@[reducible] noncomputable def ec48127_5092_1_324 :
    Nat :=
  Nat.mul (nat_lit 20493) ec48127_5092_1_276

omit g in
@[reducible] noncomputable def ec48127_5092_1_327 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_5092_1_226

omit g in
@[reducible] noncomputable def ec48127_5092_1_329 :
    Nat → Nat :=
  Nat.add ec48127_5092_1_317

omit g in
@[reducible] noncomputable def ec48127_5092_1_332 :
    Nat :=
  ec48127_5092_1_215 ec48127_5092_1_73

omit g in
@[reducible] noncomputable def ec48127_5092_1_333 :
    Nat :=
  ec48127_5092_1_221 ec48127_5092_1_65

omit g in
@[reducible] noncomputable def ec48127_5092_1_334 :
    Nat :=
  Nat.mul (nat_lit 128) ec48127_5092_1_300

omit g in
@[reducible] noncomputable def ec48127_5092_1_335 :
    Nat :=
  ec48127_5092_1_217 ec48127_5092_1_70

omit g in
@[reducible] noncomputable def ec48127_5092_1_339 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_5092_1_318

omit g in
@[reducible] noncomputable def ec48127_5092_1_340 :
    Nat :=
  ec48127_5092_1_220 ec48127_5092_1_70

omit g in
@[reducible] noncomputable def ec48127_5092_1_345 :
    Nat :=
  ec48127_5092_1_219 ec48127_5092_1_65

omit g in
@[reducible] noncomputable def ec48127_5092_1_346 :
    Nat :=
  ec48127_5092_1_218 ec48127_5092_1_73

omit g in
@[reducible] noncomputable def ec48127_5092_1_347 :
    Nat :=
  Nat.add ec48127_5092_1_294 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec48127_5092_1_350 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec48127_5092_1_316

omit g in
@[reducible] noncomputable def ec48127_5092_1_352 :
    Nat :=
  ec48127_5092_1_217 ec48127_5092_1_98

omit g in
@[reducible] noncomputable def ec48127_5092_1_354 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_5092_1_345

omit g in
@[reducible] noncomputable def ec48127_5092_1_355 :
    Nat :=
  ec48127_5092_1_215 ec48127_5092_1_114

omit g in
@[reducible] noncomputable def ec48127_5092_1_356 :
    Nat :=
  ec48127_5092_1_220 ec48127_5092_1_98

omit g in
@[reducible] noncomputable def ec48127_5092_1_357 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_5092_1_346

omit g in
@[reducible] noncomputable def ec48127_5092_1_359 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_5092_1_333

omit g in
@[reducible] noncomputable def ec48127_5092_1_360 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_5092_1_340

omit g in
@[reducible] noncomputable def ec48127_5092_1_361 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_5092_1_332

omit g in
@[reducible] noncomputable def ec48127_5092_1_362 :
    Nat :=
  ec48127_5092_1_218 ec48127_5092_1_114

omit g in
@[reducible] noncomputable def ec48127_5092_1_363 :
    Nat :=
  ec48127_5092_1_221 ec48127_5092_1_104

omit g in
@[reducible] noncomputable def ec48127_5092_1_365 :
    Nat :=
  ec48127_5092_1_0 ec48127_5092_1_347

omit g in
@[reducible] noncomputable def ec48127_5092_1_369 :
    Nat :=
  Nat.add ec48127_5092_1_193 ec48127_5092_1_209

omit g in
@[reducible] noncomputable def ec48127_5092_1_372 :
    Nat :=
  Nat.add ec48127_5092_1_162 ec48127_5092_1_195

omit g in
@[reducible] noncomputable def ec48127_5092_1_373 :
    Nat :=
  Nat.mul (nat_lit 1280) ec48127_5092_1_362

omit g in
@[reducible] noncomputable def ec48127_5092_1_375 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_5092_1_356

omit g in
@[reducible] noncomputable def ec48127_5092_1_382 :
    Nat :=
  ec48127_5092_1_214 ec48127_5092_1_246

omit g in
@[reducible] noncomputable def ec48127_5092_1_383 :
    Nat :=
  Nat.add ec48127_5092_1_246 ec48127_5092_1_199

omit g in
@[reducible] noncomputable def ec48127_5092_1_386 :
    Nat :=
  Nat.add ec48127_5092_1_250 ec48127_5092_1_174

omit g in
@[reducible] noncomputable def ec48127_5092_1_392 :
    Nat :=
  Nat.add ec48127_5092_1_244 ec48127_5092_1_223

omit g in
@[reducible] noncomputable def ec48127_5092_1_418 :
    Nat :=
  Nat.add ec48127_5092_1_251 ec48127_5092_1_334

omit g in
@[reducible] noncomputable def ec48127_5092_1_435 :
    Nat :=
  ec48127_5092_1_5 ec48127_5092_1_418

omit g in
@[reducible] noncomputable def ec48127_5092_1_436 :
    Nat :=
  ec48127_5092_1_329 ec48127_5092_1_360

omit g in
@[reducible] noncomputable def ec48127_5092_1_439 :
    Nat :=
  Nat.add ec48127_5092_1_327 ec48127_5092_1_363

omit g in
@[reducible] noncomputable def ec48127_5092_1_440 :
    Nat :=
  Nat.add ec48127_5092_1_312 ec48127_5092_1_357

omit g in
@[reducible] noncomputable def ec48127_5092_1_444 :
    Nat :=
  Nat.add ec48127_5092_1_354 ec48127_5092_1_305

omit g in
theorem ec48127_5092_1_448 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_53 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)

omit g in
theorem ec48127_5092_1_451 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_53 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)

omit g in
theorem ec48127_5092_1_452 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K) ec48127_5092_1_53 (ec48127_5092_1_415 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_454 :
    Nat :=
  ec48127_5092_1_329 ec48127_5092_1_375

omit g in
theorem ec48127_5092_1_455 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_449 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_449 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_449 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_449 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_456 :
    Nat :=
  Nat.add ec48127_5092_1_335 ec48127_5092_1_352

omit g in
@[reducible] noncomputable def ec48127_5092_1_457 :
    Nat :=
  Nat.add ec48127_5092_1_324 ec48127_5092_1_373

omit g in
@[reducible] noncomputable def ec48127_5092_1_460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec48127_5092_1_444

omit g in
@[reducible] noncomputable def ec48127_5092_1_461 :
    Nat :=
  ec48127_5092_1_28 ec48127_5092_1_436

omit g in
@[reducible] noncomputable def ec48127_5092_1_462 :
    Nat :=
  ec48127_5092_1_0 ec48127_5092_1_439

omit g in
@[reducible] noncomputable def ec48127_5092_1_463 :
    Nat :=
  ec48127_5092_1_12 ec48127_5092_1_440

omit g in
@[reducible] noncomputable def ec48127_5092_1_470 :
    Nat :=
  Nat.add ec48127_5092_1_386 ec48127_5092_1_311

omit g in
@[reducible] noncomputable def ec48127_5092_1_471 :
    Nat :=
  Nat.add ec48127_5092_1_291 ec48127_5092_1_383

omit g in
@[reducible] noncomputable def ec48127_5092_1_472 :
    Nat :=
  Nat.add ec48127_5092_1_361 ec48127_5092_1_355

omit g in
@[reducible] noncomputable def ec48127_5092_1_476 :
    Nat :=
  ec48127_5092_1_9 ec48127_5092_1_457

omit g in
@[reducible] noncomputable def ec48127_5092_1_478 :
    Nat :=
  ec48127_5092_1_28 ec48127_5092_1_454

omit g in
theorem ec48127_5092_1_489 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_116 d) :=
  fun (B K : Real) ↦ ec48127_5092_1_173 (ec48127_5092_1_428 B K)

omit g in
theorem ec48127_5092_1_491 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_116 d) :=
  fun (B K : Real) ↦ ec48127_5092_1_203 (ec48127_5092_1_428 B K)

omit g in
theorem ec48127_5092_1_494 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) d t :=
  fun (B K : Real) ↦ ec48127_5092_1_182 (ec48127_5092_1_428 B K)

omit g in
theorem ec48127_5092_1_497 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) ec48127_5092_1_116 (ec48127_5092_1_428 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_206 (ec48127_5092_1_428 B K)

omit g in
theorem ec48127_5092_1_500 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_490 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_490 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_490 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_503 :
    Nat :=
  Nat.add ec48127_5092_1_339 ec48127_5092_1_392

omit g in
theorem ec48127_5092_1_508 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_490 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_490 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_490 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_527 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec48127_5092_1_503

omit g in
theorem ec48127_5092_1_531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484

omit g in
theorem ec48127_5092_1_532 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484 ec48127_5092_1_64 ec48127_5092_1_484 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484

omit g in
theorem ec48127_5092_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484

omit g in
theorem ec48127_5092_1_536 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_533

omit g in
theorem ec48127_5092_1_538 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_533 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_5092_1_533

omit g in
@[reducible] noncomputable def ec48127_5092_1_542 :
    Nat :=
  Nat.add ec48127_5092_1_259 ec48127_5092_1_470

omit g in
@[reducible] noncomputable def ec48127_5092_1_544 :
    Nat :=
  Nat.add ec48127_5092_1_456 ec48127_5092_1_310

omit g in
@[reducible] noncomputable def ec48127_5092_1_548 :
    Nat :=
  Nat.add ec48127_5092_1_472 ec48127_5092_1_321

omit g in
@[reducible] noncomputable def ec48127_5092_1_553 :
    Nat :=
  ec48127_5092_1_5 ec48127_5092_1_544

omit g in
@[reducible] noncomputable def ec48127_5092_1_556 :
    Nat :=
  Nat.add ec48127_5092_1_462 ec48127_5092_1_350

omit g in
@[reducible] noncomputable def ec48127_5092_1_559 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec48127_5092_1_548

omit g in
theorem ec48127_5092_1_560 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_103 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)

omit g in
theorem ec48127_5092_1_561 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_103 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)

omit g in
theorem ec48127_5092_1_562 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) ec48127_5092_1_103 (ec48127_5092_1_530 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)

omit g in
theorem ec48127_5092_1_565 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_566 :
    Nat :=
  Nat.add ec48127_5092_1_365 ec48127_5092_1_460

omit g in
theorem ec48127_5092_1_568 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_564 B K)

omit g in
theorem ec48127_5092_1_569 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_564 B K)

omit g in
theorem ec48127_5092_1_571 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_564 B K)

omit g in
theorem ec48127_5092_1_573 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_564 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_564 B K)

omit g in
theorem ec48127_5092_1_581 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_183 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535

omit g in
theorem ec48127_5092_1_584 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_183 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535

omit g in
theorem ec48127_5092_1_586 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535

omit g in
theorem ec48127_5092_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 ec48127_5092_1_183 ec48127_5092_1_535 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535

omit g in
theorem ec48127_5092_1_592 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_5092_1_585

omit g in
theorem ec48127_5092_1_593 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_585

omit g in
theorem ec48127_5092_1_615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563

omit g in
theorem ec48127_5092_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563 ec48127_5092_1_74 ec48127_5092_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563

omit g in
theorem ec48127_5092_1_619 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563

omit g in
theorem ec48127_5092_1_623 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)

omit g in
theorem ec48127_5092_1_624 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_170 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)

omit g in
theorem ec48127_5092_1_625 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) ec48127_5092_1_170 (ec48127_5092_1_549 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)

omit g in
theorem ec48127_5092_1_626 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_170 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K)

omit g in
theorem ec48127_5092_1_628 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_622 B K)

omit g in
theorem ec48127_5092_1_629 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_622 B K)

omit g in
theorem ec48127_5092_1_630 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_622 B K)

omit g in
theorem ec48127_5092_1_632 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_622 B K)

omit g in
theorem ec48127_5092_1_636 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 d) :=
  fun (B K : Real) ↦ ec48127_5092_1_172 (ec48127_5092_1_577 B K)

omit g in
theorem ec48127_5092_1_637 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) ec48127_5092_1_102 (ec48127_5092_1_580 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)

omit g in
theorem ec48127_5092_1_638 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_102 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)

omit g in
theorem ec48127_5092_1_639 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_121 d) :=
  fun (B K : Real) ↦ ec48127_5092_1_207 (ec48127_5092_1_577 B K)

omit g in
theorem ec48127_5092_1_640 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_102 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)

omit g in
theorem ec48127_5092_1_641 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) d t :=
  fun (B K : Real) ↦ ec48127_5092_1_165 (ec48127_5092_1_577 B K)

omit g in
theorem ec48127_5092_1_642 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) ec48127_5092_1_121 (ec48127_5092_1_577 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_211 (ec48127_5092_1_577 B K)

omit g in
theorem ec48127_5092_1_643 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K)

omit g in
theorem ec48127_5092_1_645 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_635 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_635 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_635 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_635 B K)

omit g in
theorem ec48127_5092_1_646 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_635 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_5092_1_635 B K)

omit g in
theorem ec48127_5092_1_654 :
    ∀ (B K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) ec48127_5092_1_84 ec48127_5092_1_197 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_564 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_5092_1_84) (Nat.mul n ec48127_5092_1_197) :=
  fun (B K : Real) ↦ ec48127_5092_1_569 B K ec48127_5092_1_84 ec48127_5092_1_197

omit g in
theorem ec48127_5092_1_656 :
    ∀ (B K y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_5092_1_144) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) y l → @LT.lt.{0} Real Real.instLT ec48127_5092_1_144 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_622 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_622 B K) ec48127_5092_1_144

omit g in
theorem ec48127_5092_1_661 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_116 d) :=
  fun (B : Real) ↦ ec48127_5092_1_173 (ec48127_5092_1_647 B)

omit g in
theorem ec48127_5092_1_662 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) ec48127_5092_1_116 (ec48127_5092_1_647 B) :=
  fun (B : Real) ↦ ec48127_5092_1_206 (ec48127_5092_1_647 B)

omit g in
theorem ec48127_5092_1_664 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) d t :=
  fun (B : Real) ↦ ec48127_5092_1_182 (ec48127_5092_1_647 B)

omit g in
theorem ec48127_5092_1_666 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_116 d) :=
  fun (B : Real) ↦ ec48127_5092_1_203 (ec48127_5092_1_647 B)

omit g in
theorem ec48127_5092_1_667 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_658 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_658 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_658 B)

omit g in
theorem ec48127_5092_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 d t :=
  ec48127_5092_1_182 ec48127_5092_1_650

omit g in
theorem ec48127_5092_1_669 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_116 d) :=
  ec48127_5092_1_203 ec48127_5092_1_650

omit g in
theorem ec48127_5092_1_671 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_658 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_658 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_658 B)

omit g in
theorem ec48127_5092_1_672 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_116 d) :=
  ec48127_5092_1_173 ec48127_5092_1_650

omit g in
theorem ec48127_5092_1_673 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 ec48127_5092_1_116 ec48127_5092_1_650 :=
  ec48127_5092_1_206 ec48127_5092_1_650

omit g in
theorem ec48127_5092_1_674 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_670

omit g in
theorem ec48127_5092_1_677 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_670 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_5092_1_670

omit g in
theorem ec48127_5092_1_679 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)

omit g in
theorem ec48127_5092_1_682 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) ec48127_5092_1_179 (ec48127_5092_1_651 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)

omit g in
theorem ec48127_5092_1_684 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_179 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)

omit g in
theorem ec48127_5092_1_685 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_179 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)

omit g in
theorem ec48127_5092_1_687 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_681 K)

omit g in
theorem ec48127_5092_1_690 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_681 K)

omit g in
theorem ec48127_5092_1_691 :
    ∀ (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_681 K)

omit g in
theorem ec48127_5092_1_692 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_681 K)

omit g in
theorem ec48127_5092_1_693 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_681 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_681 K)

omit g in
theorem ec48127_5092_1_694 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_681 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_681 K)

omit g in
theorem ec48127_5092_1_711 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K) ec48127_5092_1_8 ec48127_5092_1_267 :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K) ec48127_5092_1_8 (ec48127_5092_1_198 B K) ec48127_5092_1_267 (ec48127_5092_1_452 B K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_712 :
    Nat :=
  Nat.add ec48127_5092_1_478 ec48127_5092_1_553

omit g in
@[reducible] noncomputable def ec48127_5092_1_715 :
    Nat :=
  Nat.add ec48127_5092_1_476 ec48127_5092_1_559

omit g in
theorem ec48127_5092_1_724 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) ec48127_5092_1_56 (ec48127_5092_1_371 K) :=
  fun (B K : Real) ↦ ec48127_5092_1_494 B K ec48127_5092_1_56 (ec48127_5092_1_2 B) (ec48127_5092_1_371 K) (ec48127_5092_1_497 B K)

omit g in
theorem ec48127_5092_1_733 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484 ec48127_5092_1_32 ec48127_5092_1_268 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484 ec48127_5092_1_32 ec48127_5092_1_384 ec48127_5092_1_268 ec48127_5092_1_532

omit g in
theorem ec48127_5092_1_735 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_5092_1_53 (ec48127_5092_1_415 B K)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_53 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_5092_1_448 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817220)) (ec48127_5092_1_711 B K)

omit g in
theorem ec48127_5092_1_744 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) ec48127_5092_1_79 (ec48127_5092_1_411 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_565 B K ec48127_5092_1_79 (ec48127_5092_1_262 B K) (ec48127_5092_1_411 B K) (ec48127_5092_1_562 B K)

omit g in
theorem ec48127_5092_1_749 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 ec48127_5092_1_114 ec48127_5092_1_441 :=
  ec48127_5092_1_586 ec48127_5092_1_114 ec48127_5092_1_45 ec48127_5092_1_441 ec48127_5092_1_587

omit g in
theorem ec48127_5092_1_753 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_428 B K) ec48127_5092_1_16 ec48127_5092_1_231 :=
  fun (B K : Real) ↦ ec48127_5092_1_494 B K ec48127_5092_1_16 (ec48127_5092_1_17 K) ec48127_5092_1_231 (ec48127_5092_1_724 B K)

omit g in
theorem ec48127_5092_1_760 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) ec48127_5092_1_98 (ec48127_5092_1_485 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_623 B K ec48127_5092_1_98 (ec48127_5092_1_2 B) (ec48127_5092_1_485 B K) (ec48127_5092_1_625 B K)

omit g in
theorem ec48127_5092_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563 ec48127_5092_1_4 ec48127_5092_1_275 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563 ec48127_5092_1_4 ec48127_5092_1_477 ec48127_5092_1_275 ec48127_5092_1_616

omit g in
theorem ec48127_5092_1_776 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) ec48127_5092_1_69 (ec48127_5092_1_404 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_643 B K ec48127_5092_1_69 (ec48127_5092_1_387 B K) (ec48127_5092_1_404 B K) (ec48127_5092_1_637 B K)

omit g in
theorem ec48127_5092_1_777 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) ec48127_5092_1_50 (ec48127_5092_1_408 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_641 B K ec48127_5092_1_50 (ec48127_5092_1_387 B K) (ec48127_5092_1_408 B K) (ec48127_5092_1_642 B K)

omit g in
theorem ec48127_5092_1_781 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) ec48127_5092_1_56 (ec48127_5092_1_377 B) :=
  fun (B : Real) ↦ ec48127_5092_1_664 B ec48127_5092_1_56 ec48127_5092_1_499 (ec48127_5092_1_377 B) (ec48127_5092_1_662 B)

omit g in
theorem ec48127_5092_1_783 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 ec48127_5092_1_56 ec48127_5092_1_579 :=
  ec48127_5092_1_668 ec48127_5092_1_56 ec48127_5092_1_44 ec48127_5092_1_579 ec48127_5092_1_673

omit g in
theorem ec48127_5092_1_785 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) ec48127_5092_1_104 ec48127_5092_1_558 :=
  fun (K : Real) ↦ ec48127_5092_1_679 K ec48127_5092_1_104 (ec48127_5092_1_38 K) ec48127_5092_1_558 (ec48127_5092_1_682 K)

omit g in
theorem ec48127_5092_1_787 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K) ec48127_5092_1_27 ec48127_5092_1_243 :=
  fun (B K : Real) ↦ ec48127_5092_1_565 B K ec48127_5092_1_27 (ec48127_5092_1_198 B K) ec48127_5092_1_243 (ec48127_5092_1_744 B K)

omit g in
theorem ec48127_5092_1_788 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 ec48127_5092_1_73 ec48127_5092_1_380 :=
  ec48127_5092_1_586 ec48127_5092_1_73 ec48127_5092_1_41 ec48127_5092_1_380 ec48127_5092_1_749

omit g in
theorem ec48127_5092_1_795 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) ec48127_5092_1_70 (ec48127_5092_1_422 B K) :=
  fun (B K : Real) ↦ ec48127_5092_1_623 B K ec48127_5092_1_70 (ec48127_5092_1_17 K) (ec48127_5092_1_422 B K) (ec48127_5092_1_760 B K)

omit g in
theorem ec48127_5092_1_796 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec48127_5092_1_102 (ec48127_5092_1_580 B K) ec48127_5092_1_25 ec48127_5092_1_233 :=
  fun (B K : Real) ↦ ec48127_5092_1_643 B K ec48127_5092_1_25 (ec48127_5092_1_198 B K) ec48127_5092_1_233 (ec48127_5092_1_776 B K)

omit g in
theorem ec48127_5092_1_797 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K)) (ec48127_5092_1_198 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 ec48127_5092_1_10) :=
  fun (B K : Real) ↦ ec48127_5092_1_636 B K ec48127_5092_1_10 (ec48127_5092_1_198 B K) ec48127_5092_1_274 (ec48127_5092_1_777 B K)

omit g in
theorem ec48127_5092_1_798 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_577 B K) ec48127_5092_1_10 ec48127_5092_1_274 :=
  fun (B K : Real) ↦ ec48127_5092_1_641 B K ec48127_5092_1_10 (ec48127_5092_1_198 B K) ec48127_5092_1_274 (ec48127_5092_1_777 B K)

omit g in
theorem ec48127_5092_1_800 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_5092_1_103 (ec48127_5092_1_530 B K)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_103 (nat_lit 1)) :=
  fun (B K : Real) ↦ ec48127_5092_1_560 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1571029504)) (ec48127_5092_1_787 B K)

omit g in
theorem ec48127_5092_1_802 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 (ec48127_5092_1_647 B) ec48127_5092_1_16 ec48127_5092_1_231 :=
  fun (B : Real) ↦ ec48127_5092_1_664 B ec48127_5092_1_16 (ec48127_5092_1_2 B) ec48127_5092_1_231 (ec48127_5092_1_781 B)

omit g in
theorem ec48127_5092_1_804 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535 ec48127_5092_1_11 ec48127_5092_1_224 :=
  ec48127_5092_1_586 ec48127_5092_1_11 ec48127_5092_1_44 ec48127_5092_1_224 ec48127_5092_1_788

omit g in
theorem ec48127_5092_1_808 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec48127_5092_1_116 ec48127_5092_1_650 ec48127_5092_1_16 ec48127_5092_1_231 :=
  ec48127_5092_1_668 ec48127_5092_1_16 ec48127_5092_1_499 ec48127_5092_1_231 ec48127_5092_1_783

omit g in
theorem ec48127_5092_1_809 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) ec48127_5092_1_65 ec48127_5092_1_402 :=
  fun (K : Real) ↦ ec48127_5092_1_679 K ec48127_5092_1_65 ec48127_5092_1_384 ec48127_5092_1_402 (ec48127_5092_1_785 K)

omit g in
theorem ec48127_5092_1_810 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12797952) ec48127_5092_1_170 (ec48127_5092_1_549 B K) ec48127_5092_1_7 ec48127_5092_1_258 :=
  fun (B K : Real) ↦ ec48127_5092_1_623 B K ec48127_5092_1_7 (ec48127_5092_1_262 B K) ec48127_5092_1_258 (ec48127_5092_1_795 B K)

omit g in
theorem ec48127_5092_1_816 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) ec48127_5092_1_13 ec48127_5092_1_255 :=
  fun (K : Real) ↦ ec48127_5092_1_679 K ec48127_5092_1_13 ec48127_5092_1_133 ec48127_5092_1_255 (ec48127_5092_1_809 K)

omit g in
theorem ec48127_5092_1_817 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_622 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec48127_5092_1_84)) (Nat.mul (nat_lit 5865) ec48127_5092_1_269) :=
  fun (B K : Real) ↦ ec48127_5092_1_629 B K ec48127_5092_1_84 ec48127_5092_1_269 (nat_lit 5865) (ec48127_5092_1_624 B K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12797952)) (ec48127_5092_1_810 B K))

omit g in
theorem ec48127_5092_1_823 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_179 (nat_lit 1)) :=
  fun (K : Real) ↦ ec48127_5092_1_685 K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec48127_5092_1_816 K)

omit g in
theorem ec48127_5092_1_829 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_831 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_832 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_833 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_834 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_835 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_837 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_826 B K H a)

omit g in
theorem ec48127_5092_1_840 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) ec48127_5092_1_84 ec48127_5092_1_459 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_5092_1_84) (Nat.mul n ec48127_5092_1_459) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_831 B K H a ec48127_5092_1_84 ec48127_5092_1_459

omit g in
theorem ec48127_5092_1_846 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_477 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec48127_5092_1_74 ec48127_5092_1_563 (Nat.add ec48127_5092_1_288 ec48127_5092_1_372) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_477 (nat_lit 0) (ec48127_5092_1_94 ec48127_5092_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48127_5092_1_618) (ec48127_5092_1_615 ec48127_5092_1_4 ec48127_5092_1_477 ec48127_5092_1_275 ec48127_5092_1_616) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_5092_1_618 ec48127_5092_1_288 ec48127_5092_1_372 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_5092_1_618 ec48127_5092_1_196 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_618 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 (nat_lit 0) ec48127_5092_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48127_5092_1_618) (ec48127_5092_1_619 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_5092_1_762) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_5092_1_618 ec48127_5092_1_154 ec48127_5092_1_477 ec48127_5092_1_162 ec48127_5092_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_618 ec48127_5092_1_84 ec48127_5092_1_105 (nat_lit 10000000000) (ec48127_5092_1_615 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_5092_1_762)) (ec48127_5092_1_619 ec48127_5092_1_4 ec48127_5092_1_477 ec48127_5092_1_275 ec48127_5092_1_616) ec48127_5092_1_675))

omit g in
theorem ec48127_5092_1_847 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_430 (ec48127_5092_1_815 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_430 (ec48127_5092_1_697 B K H a) (ec48127_5092_1_815 B K H a) (ec48127_5092_1_824 B K H a)

omit g in
theorem ec48127_5092_1_848 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_477 B ec48127_5092_1_846 (ec48127_5092_1_58 B K H g)

omit g in
theorem ec48127_5092_1_849 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B K (ec48127_5092_1_848 B K H g) (ec48127_5092_1_51 B K H g)

omit g in
theorem ec48127_5092_1_850 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_416 (ec48127_5092_1_812 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_416 (ec48127_5092_1_2 B) (ec48127_5092_1_812 B K H a) (ec48127_5092_1_847 B K H a)

omit g in
theorem ec48127_5092_1_851 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_5092_1_43 B K).1 (ec48127_5092_1_849 B K H g) (ec48127_5092_1_848 B K H g)

omit g in
theorem ec48127_5092_1_852 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_5092_1_43 B K).2.2.2.2.2.2.2.2.2.2.1 (ec48127_5092_1_851 B K H g)

omit g in
theorem ec48127_5092_1_853 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_406 (ec48127_5092_1_807 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_406 (ec48127_5092_1_17 K) (ec48127_5092_1_807 B K H a) (ec48127_5092_1_850 B K H a)

omit g in
theorem ec48127_5092_1_854 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_395 (ec48127_5092_1_803 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_395 (ec48127_5092_1_262 B K) (ec48127_5092_1_803 B K H a) (ec48127_5092_1_853 B K H a)

omit g in
theorem ec48127_5092_1_855 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_385 (ec48127_5092_1_794 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_385 (ec48127_5092_1_403 B K) (ec48127_5092_1_794 B K H a) (ec48127_5092_1_854 B K H a)

omit g in
theorem ec48127_5092_1_856 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_370 (ec48127_5092_1_786 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_370 (ec48127_5092_1_348 B K H a) (ec48127_5092_1_786 B K H a) (ec48127_5092_1_855 B K H a)

omit g in
theorem ec48127_5092_1_857 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_358 (ec48127_5092_1_739 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_358 (ec48127_5092_1_633 B K H a) (ec48127_5092_1_739 B K H a) (ec48127_5092_1_856 B K H a)

omit g in
theorem ec48127_5092_1_858 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_344 (ec48127_5092_1_731 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_344 (ec48127_5092_1_38 K) (ec48127_5092_1_731 B K H a) (ec48127_5092_1_857 B K H a)

omit g in
theorem ec48127_5092_1_859 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) (Real.exp K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 ec48127_5092_1_295) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_825 B K H a ec48127_5092_1_295 (Real.exp K) (ec48127_5092_1_722 B K H a) (ec48127_5092_1_858 B K H a)

omit g in
theorem ec48127_5092_1_860 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_295 (ec48127_5092_1_722 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_295 (Real.exp K) (ec48127_5092_1_722 B K H a) (ec48127_5092_1_858 B K H a)

omit g in
theorem ec48127_5092_1_861 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_272 (ec48127_5092_1_696 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_272 (ec48127_5092_1_59 K) (ec48127_5092_1_696 B K H a) (ec48127_5092_1_860 B K H a)

omit g in
theorem ec48127_5092_1_862 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 ec48127_5092_1_186) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_825 B K H a ec48127_5092_1_186 K (ec48127_5092_1_655 B K H a) (ec48127_5092_1_861 B K H a)

omit g in
theorem ec48127_5092_1_863 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_186 (ec48127_5092_1_655 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_186 K (ec48127_5092_1_655 B K H a) (ec48127_5092_1_861 B K H a)

omit g in
theorem ec48127_5092_1_864 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 ec48127_5092_1_115) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_825 B K H a ec48127_5092_1_115 B (ec48127_5092_1_608 B K H a) (ec48127_5092_1_863 B K H a)

omit g in
theorem ec48127_5092_1_865 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_115 (ec48127_5092_1_608 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_115 B (ec48127_5092_1_608 B K H a) (ec48127_5092_1_863 B K H a)

omit g in
theorem ec48127_5092_1_867 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_5092_1_331 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_438 ec48127_5092_1_68) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_828 B K H a ec48127_5092_1_68 (ec48127_5092_1_331 B K H a) ec48127_5092_1_483 (ec48127_5092_1_865 B K H a)

omit g in
theorem ec48127_5092_1_868 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) (ec48127_5092_1_331 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 ec48127_5092_1_68) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_825 B K H a ec48127_5092_1_68 (ec48127_5092_1_331 B K H a) ec48127_5092_1_483 (ec48127_5092_1_865 B K H a)

omit g in
theorem ec48127_5092_1_869 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_68 ec48127_5092_1_483 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_68 (ec48127_5092_1_331 B K H a) ec48127_5092_1_483 (ec48127_5092_1_865 B K H a)

omit g in
theorem ec48127_5092_1_870 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) K ec48127_5092_1_522 → @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_502 ec48127_5092_1_522) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_833 B K H a B K ec48127_5092_1_502 ec48127_5092_1_522 (ec48127_5092_1_828 B K H a ec48127_5092_1_115 B (ec48127_5092_1_608 B K H a) (ec48127_5092_1_863 B K H a))

omit g in
theorem ec48127_5092_1_871 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) ec48127_5092_1_136 ec48127_5092_1_473 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_5092_1_136) (Nat.add ec48127_5092_1_506 ec48127_5092_1_473) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a B ec48127_5092_1_136 ec48127_5092_1_506 ec48127_5092_1_473 (ec48127_5092_1_864 B K H a)

omit g in
theorem ec48127_5092_1_872 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (ec48127_5092_1_59 K) (ec48127_5092_1_697 B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_528 ec48127_5092_1_634) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a (ec48127_5092_1_59 K) (ec48127_5092_1_697 B K H a) ec48127_5092_1_528 ec48127_5092_1_634 (ec48127_5092_1_828 B K H a ec48127_5092_1_272 (ec48127_5092_1_59 K) (ec48127_5092_1_696 B K H a) (ec48127_5092_1_860 B K H a)) (ec48127_5092_1_825 B K H a ec48127_5092_1_430 (ec48127_5092_1_697 B K H a) (ec48127_5092_1_815 B K H a) (ec48127_5092_1_824 B K H a))

omit g in
theorem ec48127_5092_1_873 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_5092_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_438 ec48127_5092_1_3) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_828 B K H a ec48127_5092_1_3 ec48127_5092_1_384 ec48127_5092_1_237 (ec48127_5092_1_869 B K H a)

omit g in
theorem ec48127_5092_1_874 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) ec48127_5092_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 ec48127_5092_1_3) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_825 B K H a ec48127_5092_1_3 ec48127_5092_1_384 ec48127_5092_1_237 (ec48127_5092_1_869 B K H a)

omit g in
theorem ec48127_5092_1_875 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a) ec48127_5092_1_3 ec48127_5092_1_237 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_827 B K H a ec48127_5092_1_3 ec48127_5092_1_384 ec48127_5092_1_237 (ec48127_5092_1_869 B K H a)

omit g in
theorem ec48127_5092_1_877 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) B ec48127_5092_1_506 → @LE.le.{0} Real Real.instLE (ec48127_5092_1_331 B K H a) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_482 ec48127_5092_1_506) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_833 B K H a (ec48127_5092_1_331 B K H a) B ec48127_5092_1_482 ec48127_5092_1_506 (ec48127_5092_1_867 B K H a)

omit g in
theorem ec48127_5092_1_878 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) ec48127_5092_1_136 ec48127_5092_1_473 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_331 B K H a) ec48127_5092_1_136) (Nat.add ec48127_5092_1_481 ec48127_5092_1_473) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a (ec48127_5092_1_331 B K H a) ec48127_5092_1_136 ec48127_5092_1_481 ec48127_5092_1_473 (ec48127_5092_1_868 B K H a)

omit g in
theorem ec48127_5092_1_879 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_438 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_825 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7922816245892410541966052556800)) (ec48127_5092_1_875 B K H a)

omit g in
theorem ec48127_5092_1_880 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816245892410541966052556800) ec48127_5092_1_438 (ec48127_5092_1_821 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_5092_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_438 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_828 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7922816245892410541966052556800)) (ec48127_5092_1_875 B K H a)

omit g in
theorem ec48127_5092_1_881 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_5092_1_384) (Nat.mul (nat_lit 1) ec48127_5092_1_464) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_831 B K H a ec48127_5092_1_384 ec48127_5092_1_464 (nat_lit 1) (ec48127_5092_1_874 B K H a)

omit g in
theorem ec48127_5092_1_882 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_5092_1_384)) (Nat.mul (nat_lit 100) ec48127_5092_1_467) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_837 B K H a ec48127_5092_1_384 ec48127_5092_1_467 (nat_lit 100) (ec48127_5092_1_873 B K H a)

omit g in
theorem ec48127_5092_1_883 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_5092_1_262 B K) (ec48127_5092_1_113 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_582 ec48127_5092_1_732) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_834 B K H a (ec48127_5092_1_262 B K) (ec48127_5092_1_113 B K) ec48127_5092_1_582 ec48127_5092_1_732 (ec48127_5092_1_828 B K H a ec48127_5092_1_395 (ec48127_5092_1_262 B K) (ec48127_5092_1_803 B K H a) (ec48127_5092_1_853 B K H a)) (ec48127_5092_1_835 B K H a (ec48127_5092_1_17 K) (ec48127_5092_1_2 B) ec48127_5092_1_604 ec48127_5092_1_621 (ec48127_5092_1_825 B K H a ec48127_5092_1_406 (ec48127_5092_1_17 K) (ec48127_5092_1_807 B K H a) (ec48127_5092_1_850 B K H a)) (ec48127_5092_1_825 B K H a ec48127_5092_1_416 (ec48127_5092_1_2 B) (ec48127_5092_1_812 B K H a) (ec48127_5092_1_847 B K H a)))

omit g in
theorem ec48127_5092_1_884 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_348 B K H a) (ec48127_5092_1_403 B K)) (Nat.add ec48127_5092_1_557 ec48127_5092_1_574) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a (ec48127_5092_1_348 B K H a) (ec48127_5092_1_403 B K) ec48127_5092_1_557 ec48127_5092_1_574 (ec48127_5092_1_825 B K H a ec48127_5092_1_370 (ec48127_5092_1_348 B K H a) (ec48127_5092_1_786 B K H a) (ec48127_5092_1_855 B K H a)) (ec48127_5092_1_825 B K H a ec48127_5092_1_385 (ec48127_5092_1_403 B K) (ec48127_5092_1_794 B K H a) (ec48127_5092_1_854 B K H a))

omit g in
theorem ec48127_5092_1_887 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_5092_1_84) (Nat.mul (nat_lit 70) ec48127_5092_1_459) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_840 B K H a (nat_lit 70) (ec48127_5092_1_879 B K H a)

omit g in
theorem ec48127_5092_1_888 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_5092_1_84) (Nat.mul (nat_lit 1048576) ec48127_5092_1_459) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_840 B K H a (nat_lit 1048576) (ec48127_5092_1_879 B K H a)

omit g in
theorem ec48127_5092_1_889 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_5092_1_84)) (Nat.mul (nat_lit 18446744073709551616) ec48127_5092_1_453) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_837 B K H a ec48127_5092_1_84 ec48127_5092_1_453 (nat_lit 18446744073709551616) (ec48127_5092_1_880 B K H a)

omit g in
theorem ec48127_5092_1_890 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) ec48127_5092_1_140 ec48127_5092_1_465 → @LT.lt.{0} Real Real.instLT ec48127_5092_1_394 ec48127_5092_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_480 ec48127_5092_1_465) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a ec48127_5092_1_394 ec48127_5092_1_140 ec48127_5092_1_480 ec48127_5092_1_465 (ec48127_5092_1_882 B K H a)

omit g in
theorem ec48127_5092_1_891 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add (nat_lit 0) ec48127_5092_1_459) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 (nat_lit 0) ec48127_5092_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_5092_1_826 B K H a)) (ec48127_5092_1_879 B K H a)

omit g in
theorem ec48127_5092_1_892 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add (nat_lit 0) ec48127_5092_1_459) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_891 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec48127_5092_1_893 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (Real.exp K) ec48127_5092_1_539 → @LT.lt.{0} Real Real.instLT ec48127_5092_1_151 (Real.exp K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_474 ec48127_5092_1_539) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a ec48127_5092_1_151 (Real.exp K) ec48127_5092_1_474 ec48127_5092_1_539 (ec48127_5092_1_889 B K H a)

omit g in
theorem ec48127_5092_1_895 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 1980704061473102629006019133439)) ec48127_5092_1_475) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_475 Bool.true (nat_lit 1980704061473102629006019133439) (ec48127_5092_1_892 B K H a)

omit g in
theorem ec48127_5092_1_897 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_582 ec48127_5092_1_732) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_883 B K H a (ec48127_5092_1_852 B K H g)

omit g in
theorem ec48127_5092_1_900 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec48127_5092_1_773) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_773 Bool.false (nat_lit 107374182399) (ec48127_5092_1_897 B K H a g)

omit g in
theorem ec48127_5092_1_901 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_774 ec48127_5092_1_754) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_774 ec48127_5092_1_754 Bool.false Bool.false (ec48127_5092_1_900 B K H a g)

omit g in
theorem ec48127_5092_1_902 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_262 B K) ec48127_5092_1_400) (Nat.add ec48127_5092_1_583 ec48127_5092_1_479) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a (ec48127_5092_1_262 B K) ec48127_5092_1_400 ec48127_5092_1_583 ec48127_5092_1_479 (ec48127_5092_1_825 B K H a ec48127_5092_1_395 (ec48127_5092_1_262 B K) (ec48127_5092_1_803 B K H a) (ec48127_5092_1_853 B K H a)) (ec48127_5092_1_881 B K H a)

omit g in
theorem ec48127_5092_1_903 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_5092_1_38 K) K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_521 ec48127_5092_1_543) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_829 B K H a K (ec48127_5092_1_38 K) ec48127_5092_1_521 ec48127_5092_1_543 (ec48127_5092_1_828 B K H a ec48127_5092_1_186 K (ec48127_5092_1_655 B K H a) (ec48127_5092_1_861 B K H a)) (ec48127_5092_1_825 B K H a ec48127_5092_1_344 (ec48127_5092_1_38 K) (ec48127_5092_1_731 B K H a) (ec48127_5092_1_857 B K H a))

omit g in
theorem ec48127_5092_1_904 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_521 ec48127_5092_1_543) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_903 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2

omit g in
theorem ec48127_5092_1_905 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_5092_1_59 K) (Real.exp K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_537 ec48127_5092_1_529) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_829 B K H a (Real.exp K) (ec48127_5092_1_59 K) ec48127_5092_1_537 ec48127_5092_1_529 (ec48127_5092_1_828 B K H a ec48127_5092_1_295 (Real.exp K) (ec48127_5092_1_722 B K H a) (ec48127_5092_1_858 B K H a)) (ec48127_5092_1_825 B K H a ec48127_5092_1_272 (ec48127_5092_1_59 K) (ec48127_5092_1_696 B K H a) (ec48127_5092_1_860 B K H a))

omit g in
theorem ec48127_5092_1_906 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_537 ec48127_5092_1_529) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_905 B K H a (ec48127_5092_1_36 K)

omit g in
theorem ec48127_5092_1_908 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 4915199)) ec48127_5092_1_713) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_713 Bool.false (nat_lit 4915199) (ec48127_5092_1_904 B K H a)

omit g in
theorem ec48127_5092_1_909 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 107374182399)) ec48127_5092_1_714) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_714 Bool.false (nat_lit 107374182399) (ec48127_5092_1_906 B K H a)

omit g in
theorem ec48127_5092_1_910 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_728 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_716 ec48127_5092_1_728) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_716 ec48127_5092_1_728 Bool.false Bool.true (ec48127_5092_1_908 B K H a)

omit g in
theorem ec48127_5092_1_912 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_633 B K H a) ec48127_5092_1_400) (Nat.add ec48127_5092_1_551 ec48127_5092_1_479) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a (ec48127_5092_1_633 B K H a) ec48127_5092_1_400 ec48127_5092_1_551 ec48127_5092_1_479 (ec48127_5092_1_825 B K H a ec48127_5092_1_358 (ec48127_5092_1_633 B K H a) (ec48127_5092_1_739 B K H a) (ec48127_5092_1_856 B K H a)) (ec48127_5092_1_881 B K H a)

omit g in
theorem ec48127_5092_1_914 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @Eq.{1} Real (ec48127_5092_1_633 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_348 B K H a) (ec48127_5092_1_403 B K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_550 ec48127_5092_1_727) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_834 B K H a (ec48127_5092_1_633 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_348 B K H a) (ec48127_5092_1_403 B K)) ec48127_5092_1_550 ec48127_5092_1_727 (ec48127_5092_1_828 B K H a ec48127_5092_1_358 (ec48127_5092_1_633 B K H a) (ec48127_5092_1_739 B K H a) (ec48127_5092_1_856 B K H a)) (ec48127_5092_1_884 B K H a)

omit g in
theorem ec48127_5092_1_919 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_502 ec48127_5092_1_522) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_870 B K H a (ec48127_5092_1_862 B K H a)

omit g in
theorem ec48127_5092_1_920 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_502 ec48127_5092_1_522) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_919 B K H a (ec48127_5092_1_51 B K H g)

omit g in
theorem ec48127_5092_1_921 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 3276799)) ec48127_5092_1_699) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_699 Bool.false (nat_lit 3276799) (ec48127_5092_1_920 B K H a g)

omit g in
theorem ec48127_5092_1_922 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT ec48127_5092_1_151 (Real.exp K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_474 ec48127_5092_1_539) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_893 B K H a (ec48127_5092_1_859 B K H a)

omit g in
theorem ec48127_5092_1_923 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) ec48127_5092_1_136) (Nat.add ec48127_5092_1_539 ec48127_5092_1_473) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a (Real.exp K) ec48127_5092_1_136 ec48127_5092_1_539 ec48127_5092_1_473 (ec48127_5092_1_859 B K H a) (ec48127_5092_1_888 B K H a)

omit g in
theorem ec48127_5092_1_924 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec48127_5092_1_331 B K H a) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_482 ec48127_5092_1_506) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_877 B K H a (ec48127_5092_1_864 B K H a)

omit g in
theorem ec48127_5092_1_925 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_482 ec48127_5092_1_506) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_924 B K H a (ec48127_5092_1_46 B K H a)

omit g in
theorem ec48127_5092_1_926 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_717 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_708 ec48127_5092_1_717) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_708 ec48127_5092_1_717 Bool.false Bool.false (ec48127_5092_1_921 B K H a g)

omit g in
theorem ec48127_5092_1_928 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec48127_5092_1_697 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_633 B K H a) ec48127_5092_1_400) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_631 ec48127_5092_1_710) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_833 B K H a (ec48127_5092_1_697 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_633 B K H a) ec48127_5092_1_400) ec48127_5092_1_631 ec48127_5092_1_710 (ec48127_5092_1_828 B K H a ec48127_5092_1_430 (ec48127_5092_1_697 B K H a) (ec48127_5092_1_815 B K H a) (ec48127_5092_1_824 B K H a)) (ec48127_5092_1_912 B K H a)

omit g in
theorem ec48127_5092_1_929 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_5092_1_686) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_686 Bool.false (nat_lit 1638399) (ec48127_5092_1_925 B K H a)

omit g in
theorem ec48127_5092_1_931 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_5092_1_136) (Nat.add ec48127_5092_1_522 ec48127_5092_1_473) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_835 B K H a K ec48127_5092_1_136 ec48127_5092_1_522 ec48127_5092_1_473 (ec48127_5092_1_862 B K H a) (ec48127_5092_1_888 B K H a)

omit g in
theorem ec48127_5092_1_932 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LE.le.{0} Real Real.instLE (ec48127_5092_1_403 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_262 B K) ec48127_5092_1_400) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_567 ec48127_5092_1_718) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_833 B K H a (ec48127_5092_1_403 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_262 B K) ec48127_5092_1_400) ec48127_5092_1_567 ec48127_5092_1_718 (ec48127_5092_1_828 B K H a ec48127_5092_1_385 (ec48127_5092_1_403 B K) (ec48127_5092_1_794 B K H a) (ec48127_5092_1_854 B K H a)) (ec48127_5092_1_902 B K H a)

omit g in
theorem ec48127_5092_1_933 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_5092_1_136) (Nat.add ec48127_5092_1_506 ec48127_5092_1_473) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_871 B K H a (ec48127_5092_1_888 B K H a)

omit g in
theorem ec48127_5092_1_937 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_5092_1_826 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_331 B K H a) ec48127_5092_1_136) (Nat.add ec48127_5092_1_481 ec48127_5092_1_473) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_878 B K H a (ec48127_5092_1_888 B K H a)

omit g in
theorem ec48127_5092_1_939 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT ec48127_5092_1_394 ec48127_5092_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_480 ec48127_5092_1_465) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_890 B K H a (ec48127_5092_1_887 B K H a)

omit g in
theorem ec48127_5092_1_940 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_480 ec48127_5092_1_465) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_939 B K H a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec48127_5092_1_941 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 2147483647)) ec48127_5092_1_659) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_659 Bool.true (nat_lit 2147483647) (ec48127_5092_1_940 B K H a)

omit g in
theorem ec48127_5092_1_942 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_698 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_683 ec48127_5092_1_698) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_683 ec48127_5092_1_698 Bool.true Bool.false (ec48127_5092_1_941 B K H a)

omit g in
theorem ec48127_5092_1_943 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_2 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_5092_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_627 ec48127_5092_1_678) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_2 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_5092_1_136) ec48127_5092_1_627 ec48127_5092_1_678 (ec48127_5092_1_837 B K H a (ec48127_5092_1_2 B) ec48127_5092_1_620 (nat_lit 65536) (ec48127_5092_1_828 B K H a ec48127_5092_1_416 (ec48127_5092_1_2 B) (ec48127_5092_1_812 B K H a) (ec48127_5092_1_847 B K H a))) (ec48127_5092_1_933 B K H a)

omit g in
theorem ec48127_5092_1_944 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_627 ec48127_5092_1_678) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_943 B K H a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false B).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_5092_1_331 B K H a) B (ec48127_5092_1_290 B K H a) (ec48127_5092_1_46 B K H a)))

omit g in
theorem ec48127_5092_1_945 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_17 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_5092_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_614 ec48127_5092_1_689) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_17 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_5092_1_136) ec48127_5092_1_614 ec48127_5092_1_689 (ec48127_5092_1_837 B K H a (ec48127_5092_1_17 K) ec48127_5092_1_607 (nat_lit 65536) (ec48127_5092_1_828 B K H a ec48127_5092_1_406 (ec48127_5092_1_17 K) (ec48127_5092_1_807 B K H a) (ec48127_5092_1_850 B K H a))) (ec48127_5092_1_931 B K H a)

omit g in
theorem ec48127_5092_1_946 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_5092_1_740) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_740 Bool.true (nat_lit 1638399) (ec48127_5092_1_944 B K H a)

omit g in
theorem ec48127_5092_1_947 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_474 ec48127_5092_1_539) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_922 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (Real.exp K) ec48127_5092_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (Real.exp K) ec48127_5092_1_151) (ec48127_5092_1_38 K) ec48127_5092_1_450 (ec48127_5092_1_67 (nat_lit 64) (Real.exp K) ec48127_5092_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000002640) ec48127_5092_1_179 (ec48127_5092_1_651 K) (Nat.add ec48127_5092_1_566 ec48127_5092_1_556) ec48127_5092_1_450 (ec48127_5092_1_38 K) (Nat.add ec48127_5092_1_306 ec48127_5092_1_359) (ec48127_5092_1_219 ec48127_5092_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_681 K) ec48127_5092_1_133 ec48127_5092_1_396 ec48127_5092_1_306 ec48127_5092_1_359 (ec48127_5092_1_685 K ec48127_5092_1_13 ec48127_5092_1_133 ec48127_5092_1_255 (ec48127_5092_1_809 K)) (ec48127_5092_1_690 K ec48127_5092_1_384 ec48127_5092_1_333 (nat_lit 64) (ec48127_5092_1_685 K ec48127_5092_1_65 ec48127_5092_1_384 ec48127_5092_1_402 (ec48127_5092_1_785 K)))) (ec48127_5092_1_684 K ec48127_5092_1_104 (ec48127_5092_1_38 K) ec48127_5092_1_558 (ec48127_5092_1_682 K)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec48127_5092_1_691 K ec48127_5092_1_566 ec48127_5092_1_556 Bool.true Bool.true (ec48127_5092_1_691 K ec48127_5092_1_365 ec48127_5092_1_460 Bool.false Bool.true (ec48127_5092_1_694 K ec48127_5092_1_347 Bool.false (nat_lit 9) (ec48127_5092_1_687 K ec48127_5092_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_294 (nat_lit 0) (ec48127_5092_1_684 K ec48127_5092_1_13 ec48127_5092_1_133 ec48127_5092_1_255 (ec48127_5092_1_809 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_5092_1_681 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec48127_5092_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec48127_5092_1_694 K ec48127_5092_1_444 Bool.true (nat_lit 63) (ec48127_5092_1_693 K ec48127_5092_1_391 ec48127_5092_1_138 ec48127_5092_1_354 ec48127_5092_1_305 (ec48127_5092_1_692 K ec48127_5092_1_384 ec48127_5092_1_345 (nat_lit 10) (ec48127_5092_1_684 K ec48127_5092_1_65 ec48127_5092_1_384 ec48127_5092_1_402 (ec48127_5092_1_785 K))) (ec48127_5092_1_690 K ec48127_5092_1_84 ec48127_5092_1_227 (nat_lit 7) (ec48127_5092_1_823 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec48127_5092_1_64 ec48127_5092_1_484 (Nat.add ec48127_5092_1_245 ec48127_5092_1_169) ec48127_5092_1_391 ec48127_5092_1_138 (Nat.mul (nat_lit 10) ec48127_5092_1_208) (Nat.mul (nat_lit 7) ec48127_5092_1_97) (ec48127_5092_1_538 ec48127_5092_1_384 ec48127_5092_1_208 (nat_lit 10) (ec48127_5092_1_534 ec48127_5092_1_32 ec48127_5092_1_384 ec48127_5092_1_268 ec48127_5092_1_532)) (ec48127_5092_1_536 ec48127_5092_1_84 ec48127_5092_1_97 (nat_lit 7) (ec48127_5092_1_531 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_5092_1_733)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_533 ec48127_5092_1_394 ec48127_5092_1_140 ec48127_5092_1_245 ec48127_5092_1_169 (ec48127_5092_1_536 ec48127_5092_1_384 ec48127_5092_1_188 (nat_lit 100) (ec48127_5092_1_531 ec48127_5092_1_32 ec48127_5092_1_384 ec48127_5092_1_268 ec48127_5092_1_532)) (ec48127_5092_1_538 ec48127_5092_1_84 ec48127_5092_1_110 (nat_lit 70) (ec48127_5092_1_534 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_5092_1_733)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec48127_5092_1_691 K ec48127_5092_1_462 ec48127_5092_1_350 Bool.false Bool.true (ec48127_5092_1_694 K ec48127_5092_1_439 Bool.false (nat_lit 9) (ec48127_5092_1_687 K ec48127_5092_1_154 (ec48127_5092_1_38 K) ec48127_5092_1_327 ec48127_5092_1_363 (ec48127_5092_1_692 K ec48127_5092_1_84 ec48127_5092_1_226 (nat_lit 10000000000) (ec48127_5092_1_684 K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec48127_5092_1_816 K))) (ec48127_5092_1_685 K ec48127_5092_1_104 (ec48127_5092_1_38 K) ec48127_5092_1_558 (ec48127_5092_1_682 K)) (ec48127_5092_1_782 B K H g))) (ec48127_5092_1_694 K ec48127_5092_1_316 Bool.true (nat_lit 99999999551) (ec48127_5092_1_693 K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_5092_1_84 (nat_lit 0) ec48127_5092_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_5092_1_681 K)) (ec48127_5092_1_823 K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

omit g in
theorem ec48127_5092_1_948 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_743 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_742 ec48127_5092_1_743) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_742 ec48127_5092_1_743 Bool.true Bool.true (ec48127_5092_1_946 B K H a)

omit g in
theorem ec48127_5092_1_949 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_614 ec48127_5092_1_689) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_945 B K H a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false K).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (ec48127_5092_1_849 B K H g)))

omit g in
theorem ec48127_5092_1_950 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 107374182324)) ec48127_5092_1_701) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_701 Bool.true (nat_lit 107374182324) (ec48127_5092_1_947 B K H a g)

omit g in
theorem ec48127_5092_1_951 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_5092_1_741) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_741 Bool.true (nat_lit 1638399) (ec48127_5092_1_949 B K H a g)

omit g in
theorem ec48127_5092_1_952 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_748 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_707 ec48127_5092_1_748) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_707 ec48127_5092_1_748 Bool.true Bool.false (ec48127_5092_1_950 B K H a g)

omit g in
theorem ec48127_5092_1_953 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (ec48127_5092_1_81 K) (ec48127_5092_1_270 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_552 ec48127_5092_1_700) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a (ec48127_5092_1_81 K) (ec48127_5092_1_270 K) ec48127_5092_1_552 ec48127_5092_1_700 (ec48127_5092_1_837 B K H a (ec48127_5092_1_38 K) ec48127_5092_1_545 (nat_lit 65536) (ec48127_5092_1_828 B K H a ec48127_5092_1_344 (ec48127_5092_1_38 K) (ec48127_5092_1_731 B K H a) (ec48127_5092_1_857 B K H a))) (ec48127_5092_1_923 B K H a)

omit g in
theorem ec48127_5092_1_954 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_552 ec48127_5092_1_700) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_953 B K H a (ec48127_5092_1_283 K)

omit g in
theorem ec48127_5092_1_955 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 74)) ec48127_5092_1_737) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_737 Bool.true (nat_lit 74) (ec48127_5092_1_954 B K H a)

omit g in
theorem ec48127_5092_1_956 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_348 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_331 B K H a) ec48127_5092_1_136) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_570 ec48127_5092_1_663) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_830 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_348 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_331 B K H a) ec48127_5092_1_136) ec48127_5092_1_570 ec48127_5092_1_663 (ec48127_5092_1_837 B K H a (ec48127_5092_1_348 B K H a) ec48127_5092_1_554 (nat_lit 65536) (ec48127_5092_1_828 B K H a ec48127_5092_1_370 (ec48127_5092_1_348 B K H a) (ec48127_5092_1_786 B K H a) (ec48127_5092_1_855 B K H a))) (ec48127_5092_1_937 B K H a)

omit g in
theorem ec48127_5092_1_957 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_570 ec48127_5092_1_663) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_956 B K H a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_5092_1_331 B K H a)).2.1 (ec48127_5092_1_290 B K H a))

omit g in
theorem ec48127_5092_1_958 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_736 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_738 ec48127_5092_1_736) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_738 ec48127_5092_1_736 Bool.true Bool.true (ec48127_5092_1_955 B K H a)

omit g in
theorem ec48127_5092_1_959 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_5092_1_734) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a ec48127_5092_1_734 Bool.true (nat_lit 1638399) (ec48127_5092_1_957 B K H a)

omit g in
theorem ec48127_5092_1_960 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_708 ec48127_5092_1_717) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_926 B K H a g (ec48127_5092_1_909 B K H a)

omit g in
theorem ec48127_5092_1_961 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_779 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_775 ec48127_5092_1_779) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_775 ec48127_5092_1_779 Bool.false Bool.true (ec48127_5092_1_960 B K H a g)

omit g in
theorem ec48127_5092_1_963 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_683 ec48127_5092_1_698) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_942 B K H a (ec48127_5092_1_929 B K H a)

omit g in
theorem ec48127_5092_1_975 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_742 ec48127_5092_1_743) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_948 B K H a (ec48127_5092_1_951 B K H a g)

omit g in
theorem ec48127_5092_1_978 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_738 ec48127_5092_1_736) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_958 B K H a (ec48127_5092_1_959 B K H a)

omit g in
theorem ec48127_5092_1_979 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_801 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_799 ec48127_5092_1_801) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_799 ec48127_5092_1_801 Bool.true Bool.true (ec48127_5092_1_978 B K H a)

omit g in
theorem ec48127_5092_1_986 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_799 ec48127_5092_1_801) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_979 B K H a (ec48127_5092_1_975 B K H a g)

omit g in
theorem ec48127_5092_1_987 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) ec48127_5092_1_839 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.add ec48127_5092_1_838 ec48127_5092_1_839) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_5092_1_836 B K H a ec48127_5092_1_838 ec48127_5092_1_839 Bool.true Bool.true (ec48127_5092_1_986 B K H a g)

omit g in
theorem ec48127_5092_1_1016 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.add ec48127_5092_1_205 ec48127_5092_1_201) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_5092_1_695 B K H a) (ec48127_5092_1_30 K))) ↦ ec48127_5092_1_706 B K H a ec48127_5092_1_139 (ec48127_5092_1_996 B K H a) ec48127_5092_1_205 ec48127_5092_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_1014 B K H a) ec48127_5092_1_84 ec48127_5092_1_126 (nat_lit 42949672891279474687) (ec48127_5092_1_704 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565117898752)) (ec48127_5092_1_789 B K H a))) (ec48127_5092_1_702 B K H a ec48127_5092_1_6 (ec48127_5092_1_996 B K H a) ec48127_5092_1_281 (ec48127_5092_1_703 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 171798691565117898760) ec48127_5092_1_119 (ec48127_5092_1_755 B K H a) (Nat.add ec48127_5092_1_397 ec48127_5092_1_466) ec48127_5092_1_139 (ec48127_5092_1_996 B K H a) (Nat.mul (nat_lit 42949672891279474687) ec48127_5092_1_168) (ec48127_5092_1_127 ec48127_5092_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_5092_1_997 B K H a) ec48127_5092_1_84 ec48127_5092_1_168 (nat_lit 42949672891279474687) (ec48127_5092_1_1009 B K H a)) (ec48127_5092_1_1007 B K H a ec48127_5092_1_55 (ec48127_5092_1_996 B K H a) (ec48127_5092_1_992 B K H a) (ec48127_5092_1_1012 B K H a)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_997 B K H a) ec48127_5092_1_397 ec48127_5092_1_466 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_997 B K H a) ec48127_5092_1_148 (ec48127_5092_1_1004 B K H a) ec48127_5092_1_261 ec48127_5092_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_5092_1_997 B K H a) ec48127_5092_1_84 ec48127_5092_1_185 (nat_lit 42949672891279474688) (ec48127_5092_1_1007 B K H a (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565117898760)) (ec48127_5092_1_842 B K H a))) (ec48127_5092_1_990 B K H a ec48127_5092_1_14 (ec48127_5092_1_1004 B K H a) ec48127_5092_1_241 (ec48127_5092_1_999 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec48127_5092_1_148 (ec48127_5092_1_30 K) (ec48127_5092_1_1004 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 171798691565122355204) ec48127_5092_1_100 (ec48127_5092_1_442 K) (Nat.add ec48127_5092_1_426 ec48127_5092_1_504) ec48127_5092_1_148 (ec48127_5092_1_30 K) (Nat.mul (nat_lit 42949672891279474688) ec48127_5092_1_166) (ec48127_5092_1_155 ec48127_5092_1_33) (ec48127_5092_1_588 K (nat_lit 42949672891279474688) (ec48127_5092_1_784 K)) (ec48127_5092_1_511 K ec48127_5092_1_33 (ec48127_5092_1_30 K) ec48127_5092_1_257 (ec48127_5092_1_730 K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_516 K) ec48127_5092_1_426 ec48127_5092_1_504 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_516 K) ec48127_5092_1_412 Bool.true (nat_lit 65535) (ec48127_5092_1_526 K ec48127_5092_1_143 (ec48127_5092_1_59 K) ec48127_5092_1_225 ec48127_5092_1_315 (ec48127_5092_1_524 K ec48127_5092_1_84 ec48127_5092_1_213 (nat_lit 655359998951424) (ec48127_5092_1_511 K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 171798691565122355204)) (ec48127_5092_1_759 K))) (ec48127_5092_1_515 K ec48127_5092_1_48 (ec48127_5092_1_59 K) (ec48127_5092_1_367 K) (ec48127_5092_1_510 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec48127_5092_1_143 (Real.exp K) (ec48127_5092_1_59 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2621440000262148) ec48127_5092_1_106 (ec48127_5092_1_431 K) (Nat.add ec48127_5092_1_427 ec48127_5092_1_501) ec48127_5092_1_143 (Real.exp K) (Nat.mul (nat_lit 655359998951424) ec48127_5092_1_163) (ec48127_5092_1_146 ec48127_5092_1_19) (ec48127_5092_1_576 K (nat_lit 655359998951424) (ec48127_5092_1_780 K)) (ec48127_5092_1_496 K ec48127_5092_1_19 (Real.exp K) ec48127_5092_1_277 (ec48127_5092_1_725 K)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_5092_1_492 K) ec48127_5092_1_427 ec48127_5092_1_501 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_492 K) ec48127_5092_1_414 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_5092_1_492 K) ec48127_5092_1_154 (ec48127_5092_1_38 K) ec48127_5092_1_235 ec48127_5092_1_302 (ec48127_5092_1_507 K ec48127_5092_1_84 ec48127_5092_1_164 (nat_lit 10000000000) (ec48127_5092_1_496 K (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2621440000262148)) (ec48127_5092_1_752 K))) (ec48127_5092_1_488 K ec48127_5092_1_54 (ec48127_5092_1_38 K) (ec48127_5092_1_366 K) (ec48127_5092_1_493 K)) (ec48127_5092_1_782 B K H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_5092_1_492 K) (ec48127_5092_1_81 K) (ec48127_5092_1_270 K) ec48127_5092_1_341 ec48127_5092_1_398 (ec48127_5092_1_507 K (ec48127_5092_1_38 K) ec48127_5092_1_309 (nat_lit 65536) (ec48127_5092_1_496 K ec48127_5092_1_54 (ec48127_5092_1_38 K) (ec48127_5092_1_366 K) (ec48127_5092_1_493 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_492 K) (Real.exp K) ec48127_5092_1_136 ec48127_5092_1_236 ec48127_5092_1_282 (ec48127_5092_1_488 K ec48127_5092_1_19 (Real.exp K) ec48127_5092_1_277 (ec48127_5092_1_725 K)) (ec48127_5092_1_576 K (nat_lit 1048576) (ec48127_5092_1_780 K))) (ec48127_5092_1_283 K)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48127_5092_1_59 K) (Real.exp K) (ec48127_5092_1_36 K))))) (ec48127_5092_1_526 K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_5092_1_59 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_5092_1_30 K) ec48127_5092_1_136) ec48127_5092_1_337 ec48127_5092_1_401 (ec48127_5092_1_524 K (ec48127_5092_1_59 K) ec48127_5092_1_314 (nat_lit 65536) (ec48127_5092_1_511 K ec48127_5092_1_48 (ec48127_5092_1_59 K) (ec48127_5092_1_367 K) (ec48127_5092_1_510 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_516 K) (ec48127_5092_1_30 K) ec48127_5092_1_136 ec48127_5092_1_232 ec48127_5092_1_230 (ec48127_5092_1_515 K ec48127_5092_1_33 (ec48127_5092_1_30 K) ec48127_5092_1_257 (ec48127_5092_1_730 K)) (ec48127_5092_1_588 K (nat_lit 1048576) (ec48127_5092_1_784 K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec48127_5092_1_30 K)).2.1 (ec48127_5092_1_160 K))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec48127_5092_1_30 K) (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_1015 B K H a h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_5092_1_997 B K H a) (ec48127_5092_1_1004 B K H a) (ec48127_5092_1_1010 B K H a) ec48127_5092_1_247 ec48127_5092_1_393 (ec48127_5092_1_1007 B K H a ec48127_5092_1_14 (ec48127_5092_1_1004 B K H a) ec48127_5092_1_241 (ec48127_5092_1_999 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_5092_1_997 B K H a) (ec48127_5092_1_996 B K H a) ec48127_5092_1_84 ec48127_5092_1_293 ec48127_5092_1_168 (ec48127_5092_1_990 B K H a ec48127_5092_1_55 (ec48127_5092_1_996 B K H a) (ec48127_5092_1_992 B K H a) (ec48127_5092_1_1012 B K H a)) (ec48127_5092_1_1009 B K H a)) (ec48127_5092_1_994 B K H a))))

/-! ## Target -/

/-! ## Lift -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

def span (a : ℝ) : ℝ := exp (-a * P.X) * P.H

/-- Packet systems and degree parameters satisfying `q ≥ exp (H^2)`. -/
structure Setup where
  q : ℕ
  huge : exp (P.H ^ 2) ≤ q
  T : ℕ
  Tlo : P.σ.gamma * P.σ.n * q ≤ T
  Thi : (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q
  W : PacketSys (Mask P)
  strong : W.Strong P.σ.a q

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


